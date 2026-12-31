"""Convert the REVTeX article into a linked, offline MathML reader."""
from hashlib import sha256
from html import escape as esc
import json
from pathlib import Path
import re
import subprocess as sp

from explorer import data_json, fill, require, slug

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "paper"
LABEL = r"\\label\{([^}]+)\}"

CLAIM = r"(theorem|proposition|lemma|corollary)"
MACROS = "\n".join(line for line in (PAPER/"layout.tex").read_text().splitlines()
                   if line.startswith(r"\newcommand") and "}[1]" not in line)


def pandoc(content, source, target, *opts):
    job = sp.run(["pandoc","-f",source,"-t",target,"--wrap=none",*opts],
                 input=content, capture_output=True, text=True, encoding="utf-8")
    require(not job.returncode and not job.stderr.strip(), job.stderr[:2000])
    return job.stdout


def references(cited):
    bib = (PAPER / "refs.bib").read_text()
    entries = json.loads(pandoc(re.sub(r"(?m)^@CONTROL.*","",bib), "biblatex","csljson"))
    rows = {r["id"]:r for r in entries}
    refs = []
    for key,n in sorted(cited.items(),key=lambda x:x[1]):
        rec=rows[key]
        authors = ", ".join(a.get("literal") or " ".join(
            a[s] for s in ("given","dropping-particle","non-dropping-particle","family") if a.get(s))
            for a in rec.get("author",[]))
        year = rec["issued"]["date-parts"][0][0]
        entry=bib.split("{"+key+",",1)[1].split("\n@",1)[0]
        arxiv=re.search(r"\\arxiv\{([^}]+)\}",entry)
        url=rec.get("URL") or ("https://doi.org/"+rec["DOI"] if "DOI" in rec else None)
        title=esc(rec["title"])
        if "$" in title:
            # Convert math in bibliography titles as in the main article.
            title=pandoc(rec["title"],"markdown+tex_math_dollars","html5",
                         "--math-method=mathml").strip().removeprefix("<p>").removesuffix("</p>")
        if url:
            title=f'<a href="{esc(url)}">{title}</a>'
        extra=[]
        if "container-title" in rec:
            vol=rec.get("volume","")+(" ("+rec["issue"]+")" if "issue" in rec else "")
            extra.append(esc(f'{rec["container-title"]} {vol}, {rec.get("page","")}'))
        if "publisher" in rec:
            extra.append(esc(rec["publisher"]))
        note=rec.get("note","").strip().rstrip(".")
        if note:
            # Keep each link attached to its own label in a multi-link note.
            rendered=esc(note)
            for url,label in re.findall(r"\\href\{([^}]+)\}\{([^{}]+)\}",entry):
                name=esc(label.replace(r'\"o','ö').replace("~","\u00a0"))
                require(name in rendered, "Missing bibliography link label in "+key)
                rendered=rendered.replace(name, f'<a href="{esc(url)}">{name}</a>',1)
            extra.append(rendered)
        if arxiv:
            extra.append(f'<a href="https://arxiv.org/abs/{arxiv[1]}">arXiv {arxiv[1]}</a>')
        detail = title + ((" " if title.endswith(("?","!")) else ". ")+". ".join(extra) if extra else "")
        refs.append(f'<li id="ref-{n}">{esc(authors)} ({year}). {detail}.</li>')
    return '<section id="references"><h2>References</h2><ol>'+"\n".join(refs)+'</ol></section>'



# Preserve line ranges by tokenizing each original source file before converting it.
TOKENS = re.compile(
    r"\\begin\{(?P<block>equation|placedfigure)\}.*?\\end\{(?P=block)\}"
    r"|\\\[.*?\\\]|\\(?:sect|subsect)\{[^{}]*\}(?:\s*" + LABEL + r")?"
    r"|\\end\{(?:theorem|proposition|lemma|corollary|proof)\}"
    r"|\n[ \t]*\n", re.S)
LEADS = {
    "What a prescribed loss buys": "prescribed-loss",
    "Deterministic errors": "deterministic-errors",
    "Very small missing sets": "tiny-holes",
    "Two fine operators": "fine-operators",
    "Summing the groups": "summing-groups",
    "Limits of the estimates": "limits",
    "Recovering the sampling lower bound": "second-obstruction",
    "Main results": "verification-main",
    "Further results": "verification-more",
    "Reproduction": "reproduction",
}


def files(stem="article"):
    src = (PAPER/(stem+".tex")).read_text()
    if stem in {"article", "appendices"}:
        for name in re.findall(r"\\input\{([^}]+)\}",src):
            if name not in ("layout","bibliography"):
                yield from files(name)
    else:
        yield stem, src


def notes(library):
    result = {}
    for row in (HERE/"notes.txt").read_text().splitlines():
        if not row or row.startswith("#"):
            continue
        key, title, note, demo, names = row.split("|")
        require(key not in result and title and note, "Missing or duplicate annotation "+key)
        targets = library.labels.get(key, {}).get("names", []) + names.split()
        require(all(library.supports(k) for k in targets), f"Missing proof for {key}: {targets}")
        result[key] = dict(title=title, note=note, demo=demo, targets=list(dict.fromkeys(targets)))
    return result


class Reader:
    def __init__(self, markers, pdf, meta, library):
        self.pdf, self.meta = pdf, meta
        labels, self.cited = markers
        self.labels = {k:v for k,v in labels.items() if ":" in k}
        self.page_count = labels["LastPage"][1]
        self.topics = notes(library)
        self.data, self.sources = {}, {}
        self.units, self.links, self.toc, self.menu, self.eqs = [], [], [], [], []
        self.claims, self.par, self.sub, self.proof_index = 0, 0, 0, 0
        self.section = self.topic = self.base = "abstract"
        self.heading = self.number = "Abstract"
        self.section_page = 1
        self.last_claim = None

    def protect(self,html):
        self.links.append(html)
        return f"ZZLINK{len(self.links)-1}ZZ"

    def unit(self,source):
        def link(m):
            name=m[2]
            number=self.labels[name][0]
            return self.protect(f'<a href="#{slug(name)}">{esc(number)}</a>')

        def cite(m):
            nums=[self.cited[s.strip()] for s in m[2].split(",")]
            detail=", "+esc(m[1].replace("~"," ").replace("--","–")) if m[1] else ""
            return self.protect('<span class="citation">['+", ".join(
                f'<a href="#ref-{n}" aria-label="Reference {n}">{n}</a>' for n in nums)+detail+']</span>')

        s=re.sub(r"\n\s*\n", "\n", re.sub(LABEL,"",source))
        s=re.sub(r"\\eqref\{([^}]+)\}",r"(\\ref{\1})",s)
        s=re.sub(r"\\(ref)\{([^}]+)\}",link,s)
        s=re.sub(r"\\cite(?:\[([^\]]+)\])?\{([^}]+)\}",cite,s)
        s=re.sub(r"\\rm\s+([a-zA-Z]+)",r"\\mathrm{\1}",s)
        s=re.sub(r"\\hspace\{\d+mm\}",r"\\qquad ",s)
        s=re.sub(r"\\\\\[-?\d+pt\]",r"\\\\",s)
        s=s.replace(r"\nonumber","").replace(r"\noindent","")
        if s.startswith((r"\begin{equation}",r"\begin{multline",r"\begin{align",r"\begin{gather")):
            kind=re.match(r"\\begin\{([^}]+)\}",s)[1]
            s=s[len(r"\begin{"+kind+"}"):-len(r"\end{"+kind+"}")].strip()
            if kind.startswith(("align","gather","multline")):
                nested="aligned" if "align" in kind else "gathered"
                s=r"\begin{"+nested+"}"+s+r"\end{"+nested+"}"
            s=r"\["+s+r"\]"
        if s.startswith(r"\["):
            s=s.replace(r"\hline","")
        s=s.replace(r"\qedhere","").replace(r"\smallskip","")
        require(s.strip(),"Empty passage in "+source)
        self.units.append(s.strip())
        return f"ZZUNIT{len(self.units)-1}ZZ"

    def mathml(self,doc):
        marker="ZZFIELDBREAKZZ"
        tex=MACROS+"\n\\begin{document}\n"+("\n\n"+marker+"\n\n").join(self.units)
        html=pandoc(tex+"\n\\end{document}", "latex","html5","--math-method=mathml")
        parts=html.strip().split(f"<p>{marker}</p>")
        require(len(parts)==len(self.units),f"Converted {len(parts)}/{len(self.units)} blocks")
        result=[]
        for part,raw in zip(parts,self.units):
            txt=part.strip()
            require(txt.startswith("<p>") and txt.endswith("</p>") and txt.count("<p>")==1,
                    f"Unexpected layout in {raw[:140]} / {txt[:140]}")
            require(txt.count('<math display="inline"')==raw.count("$")//2,"Inline math "+raw[:140])
            require(txt.count('<math display="block"')==int(raw.startswith(r"\[")), "Display math "+raw[:120])
            require('class="math ' not in txt and "data-reference=" not in txt,"Unconverted "+raw)
            txt=txt[3:-4].replace("<mtable>",'<mtable displaystyle="true">')
            txt=re.sub(r"ZZLINK(\d+)ZZ",lambda m:self.links[int(m[1])],txt)
            result.append(txt)
        return re.sub(r"ZZUNIT(\d+)ZZ",lambda m:result[int(m[1])],doc)


    def heading_html(self, text):
        title = re.sub(LABEL,"",text).strip().split("{",1)[1][:-1].replace(r"\'e","é")
        self.heading = title
        if text.startswith(r"\sect"):
            key = re.search(LABEL,text)[1]
            self.section = slug(key)
            number, self.section_page = self.labels[key]
            self.number = ("Appendix " if key.startswith("app:") else "Section ") + number
            self.sub, self.proof_index = 0, 0
            self.topic = self.base = self.section
            self.toc.append((self.section, number, self.topics[self.section]["title"]))
            self.menu.append((self.section,self.number+" · "+title))
            return f'<h2 id="{self.section}"><span>{self.number}</span>{esc(title)}</h2>'
        self.sub += 1
        self.topic = self.base = self.section+"-sub"+str(self.sub)
        number = self.toc[-1][1]+"."+str(self.sub)
        self.menu.append((self.topic,"　"+number+" "+title))
        return f'<h3 id="{self.topic}"><span class="subno">{number}</span>{esc(title)}</h3>'

    def passage(self, src, path, start, end):
        labels = re.findall(LABEL,src)
        require(len(labels)<=1, "Multiple labels in "+src[:140])
        key = slug(labels[0]) if labels else None
        page = self.labels[labels[0]][1] if labels else self.section_page
        category = "prose"
        if src.startswith(r"\begin{placedfigure}"):
            number = self.labels[labels[0]][0]
            loc = "Figure "+number
            caption = re.search(r"\\caption\{(.*)\}\s*\\end\{placedfigure\}",src,re.S)[1]
            content = (f'<figure><img src="guide/peaks-levels.svg" width="236" height="193" '
                       f'alt="A heat map of fifteen peaks. The sum grows as both levels increase.">'
                       f'<figcaption><em>{loc}.</em> {self.unit(caption)} '
                       '<a href="index.html#weights">Try the interactive figure →</a></figcaption></figure>')
            category = "figure"
        elif src.startswith((r"\begin{equation}",r"\[")):
            number = self.labels[labels[0]][0] if labels else ""
            if number:
                self.eqs.append(number)
            loc = f"Equation ({number})" if number else "Formula · "+self.heading
            counter = f'<span class="num">({number})</span>' if number else ""
            content = (f'<div class="formula"><div class="display" tabindex="0" role="group" '
                       f'aria-label="{esc(loc)}">{self.unit(src)}</div>{counter}</div>')
            category = "equation"
        else:
            claim = re.match(r"\\begin\{"+CLAIM+r"\}(?:\[([^\]]+)\])?",src)
            proof = re.match(r"\\begin\{proof\}(?:\[([^\]]+)\])?", src)
            lead = re.match(r"\\lead\{([^}]+)\}",src)
            if claim:
                loc = claim[1].title()+" "+self.labels[labels[0]][0]
                self.last_claim = self.topic = key
                title = self.topics[key]["title"]
                src = r"\emph{"+loc+(" ("+claim[2]+")" if claim[2] else "")+".} "+src[claim.end():]
                self.claims += 1
                category = "claim"
                self.menu.append((key,"　"+loc+" · "+title))
            elif self.section=="abstract":
                key, category, loc = "abstract","summary","Abstract"
            elif lead:
                key = self.topic = LEADS[lead[1]]
                loc = lead[1]
                src = r"\emph{"+loc+r".} "+src[lead.end():]
                self.menu.append((key,"　"+loc))
            elif proof:
                if proof[1]:
                    self.proof_index += 1
                    subject = re.search(r"\\ref\{([^}]+)\}",proof[1])[1]
                    option = "proof-"+self.section.removeprefix("sec-")+"-"+str(self.proof_index)
                    self.topic = option if option in self.topics else slug(subject)
                else:
                    self.topic = self.last_claim
                require(self.topic in self.topics,"No heading for proof "+src[:100])
                loc = "Proof · "+self.topics[self.topic]["title"]
                src = r"\emph{"+(proof[1] or "Proof")+".} "+src[proof.end():]
            else:
                self.par += 1
                loc = self.number+" · Passage "+str(self.par)
            content = "<p>"+self.unit(src)+"</p>"
        if not key:
            key = "p-"+sha256((self.section+" "+" ".join(src.split())).encode()).hexdigest()[:12]
            if key in self.data:
                key += "-"+str(len(self.data))
        require(key not in self.data, "Duplicate anchor "+key)
        topic = key if key in self.topics else self.topic
        require(topic in self.topics, "Missing topic "+str(topic))
        self.data[key] = dict(label=loc, topic=topic, section=self.section, page=page,
                              exact=bool(labels) or category=="summary", source=path, start=start, end=end)
        return (f'<div id="{key}" class="passage {category}"><button type="button" class="annotate" '
                f'aria-label="Review {esc(loc)}" title="Explain or annotate"><svg width="20" height="20" '
                f'aria-hidden="true"><use href="#bubble"/></svg></button>{content}</div>')

    def body(self):
        chunks = []
        inline = 0
        for stem, src in files():
            path = "paper/"+stem+".tex"
            self.sources[path] = src
            inline += src.count("$")//2

            def add(i,j):
                piece = src[i:j]
                if not piece.strip():
                    return
                start = src.count("\n",0,i+len(piece)-len(piece.lstrip()))+1
                end = src.count("\n",0,i+len(piece.rstrip()))+1
                chunks.append(self.passage(piece.strip(),path,start,end))

            pos = 0
            if stem == "opening":
                match = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}",src,re.S)
                add(match.start(1), match.end(1))
                pos = src.index(r"\sect")
            for m in TOKENS.finditer(src,pos):
                add(pos,m.start())
                text = m[0]
                if text.startswith((r"\sect",r"\subsect")):
                    chunks.append(self.heading_html(text))
                elif text.startswith(r"\end{"):
                    if text == r"\end{proof}":
                        chunks[-1] = chunks[-1].replace('class="passage ', 'class="passage end-proof ',1)
                    self.topic = self.base
                elif text.strip():
                    add(m.start(),m.end())
                pos = m.end()
            add(pos,len(src))
        equations = [n for k,(n,_) in self.labels.items() if k.startswith("eq:")]
        require(self.eqs==equations,"Equation order changed "+str(self.eqs))
        require(self.claims==sum(k.startswith(("th:","prop:","lem:","cor:")) for k in self.labels),
                "Claim count mismatch")
        require(len(self.toc)==sum(k.startswith(("sec:", "app:")) for k in self.labels),"Wrong section count")
        content = self.mathml("\n".join(chunks))
        require(content.count('<math display="inline"')==inline, "Lost inline mathematics")
        require(content.count('<math display="block"')==sum(s.startswith(r"\[") for s in self.units),
                "Lost display mathematics")
        return content+"\n"+references(self.cited)

    def render(self,header):
        body = self.body()
        toc = '<a href="#abstract">Abstract</a>'+''.join(
            f'<a href="#{tag}"><span>{num}</span>{esc(txt)}</a>' for tag,num,txt in self.toc)
        toc += '<a href="#references">References</a>'
        menu = ''.join(f'<option value="{key}">{esc(title)}</option>' for key,title in self.menu)
        payload = data_json(dict(items=self.data,topics=self.topics,file="letter.html",pdf=self.pdf,
                                 sources=self.sources))
        intro = """<h2>Where to begin</h2>
<p>Select any passage for its explanation, original LaTeX and related proof links.</p>
<a href="#th-sampling">How many points suffice?</a>
<a href="#cor-power">When is loss bounded?</a>
<a href="#th-volume">How much can be missing?</a>
<a href="#prop-weight">How are weights chosen?</a>
<a href="#deterministic-errors">Do adaptive queries help?</a>
<a href="#th-energy">Where does the energy go?</a>
<a href="#fig-peaks">Inspect the peak map</a>
<a href="#app-verification">What did Lean check?</a>"""
        editions = (f'<a href="{self.pdf}">Article PDF</a><a href="#app-moments">Appendices</a>'
                    '<a href="paper/article.tex">LaTeX source</a><a href="lean.html">Lean proofs</a>')
        doc = fill((HERE/"reader.template").read_text(), HEADER=header, BODY=body,
                   TITLE=esc(self.meta["title"]), NAME=esc(self.meta["author"]), DATE=esc(self.meta["date"]),
                   EMAIL=esc(self.meta["email"]), START="Abstract", SOURCE="article", TOC=toc, MENU=menu,
                   COUNT=str(len(self.eqs)), MAP=payload, EXAMPLE=self.labels["eq:global"][0],
                   INTRO=intro, EDITIONS=editions)
        ids = set(re.findall(r' id="([^"]+)"',doc))
        keys = {slug(k) for k in self.labels}
        require(keys<=ids, "Missing anchor "+str(keys-ids))
        used = {p["topic"] for p in self.data.values()} | {id for id,_ in self.menu}
        require(not self.topics.keys()-used, "Unused notes "+str(self.topics.keys()-used))
        print(f"Article reader: {len(self.data)} passages, {len(self.topics)} notes, {len(self.eqs)} equations, "
              f"{self.claims} results, {len(self.cited)} references.")
        return doc
