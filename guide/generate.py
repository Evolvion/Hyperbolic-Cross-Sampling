#!/usr/bin/env python3
"""Regenerate all three file:// readers from the article and the Lean inventory."""
import argparse
from html import escape, unescape
from pathlib import Path
import re
import sys

from explorer import Library, fill, paper_map, require, slug

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import build


def metadata():
    art = (build.PAPER / "article.tex").read_text()
    layout = (build.PAPER / "layout.tex").read_text()
    return dict(author=re.search(r"\\author\{(.*?)\}", art)[1],
                email=re.search(r"\\email\{(.*?)\}", art)[1],
                date=re.search(r"\\newcommand\{\\paperdate\}\{(.*?)\}", layout)[1],
                title=re.search(r"\\newcommand\{\\fulltitle\}\{(.*?)\}", art)[1])


def header(page, title, description, author):
    script = {"index":"main", "letter":"reader", "lean":"explorer"}[page]
    styles = ('<script defer src="guide/math.js"></script>' if page == "index" else
              f'<link rel="stylesheet" href="guide/{script}.css">')
    text = fill((HERE/"header.template").read_text(), AUTHOR=escape(author), TITLE=escape(title),
                DESCRIPTION=escape(description), STYLES=styles, SCRIPT=script,
                PAGE={"index":"home", "letter":"reading", "lean":"proofs"}[page], PDF=build.PDF)
    return text.replace(f'<a href="{page}.html">', f'<a href="{page}.html" aria-current="page">', 1)


def home(library, meta):
    rows = []
    for key in ["th-sampling","cor-power","th-volume","prop-weight","th-energy","th-moment"]:
        r = library.labels[key]
        rows.append(f'<div class="path"><a href="letter.html#{key}">{r["label"]} · {r["title"]}</a>'
                    f'<a href="lean.html#{r["names"][0]}" aria-label="Lean proof for {r["label"]}">Lean →</a></div>')
    return header("index", "Interactive guide · Hyperbolic cross",
                  "Explore the geometry of the hyperbolic cross, Fejér peak weights, sampling and missing volumes.",
                  meta["author"]) + fill((HERE/"home.template").read_text(), PDF=build.PDF,
        AUTHOR=escape(meta["author"]), ARTICLE=escape(meta["title"]), DATE=escape(meta["date"]),
        COUNT=len(library.proofs), QUICK="\n".join(rows))


def validate(pages, article, library):
    ids = {}
    for name, html in pages.items():
        anchors = re.findall(r' id="([^"]+)"', html)
        require(len(anchors) == len(set(anchors)), "Duplicate ID in "+name)
        require(not re.search(r"@@[A-Z]+@@|ZZ(?:LINK|UNIT)\d+ZZ", html), "Template residue in "+name)
        require(not re.search(r'<(?:script|img|link)\b[^>]*(?:src|href)="(?:https?:)?//', html),
                "External asset in "+name)
        ids[name] = set(anchors)

    def check(name, url):
        if url.startswith(("mailto:", "https://")):
            return
        dest, _, key = url.partition("#")
        dest = dest or name
        require(dest in pages or (ROOT/dest).is_file(), f"Missing file at {url} from {name}")
        if not key:
            return
        if dest == build.PDF:
            require(key.startswith("page=") and 1 <= int(key[5:]) <= article.page_count, "PDF page "+url)
        elif dest == "lean.html":
            require(key in ids[dest] or library.supports(key), "Missing Lean destination "+url)
        else:
            require(key in ids.get(dest, set()), "Missing anchor "+url)

    for name, html in pages.items():
        for link in re.findall(r' (?:href|src)="([^"]+)"', html):
            check(name, unescape(link))
    for k, item in article.data.items():
        check("letter.html", "#"+k)
        check("letter.html", item["source"])
        check("letter.html", build.PDF+"#page="+str(item["page"]))
        topic = article.topics[item["topic"]]
        for target in topic["targets"]:
            check("letter.html", "lean.html#"+target)
        if topic.get("demo"):
            check("letter.html", "index.html#"+topic["demo"])
    for key in library.labels:
        check("lean.html", "letter.html#"+key)
        require(set(library.labels[key]["names"]) <= set(article.topics[key]["targets"]),
                "Reader and proof index diverged at "+key)
    for m in library.modules.values():
        check("lean.html", "letter.html#"+m["topic"])
        check("lean.html", m["path"])
        for mod in m["imports"]:
            check("lean.html","lean.html#"+mod)
    print(f"Checked 3 offline pages, {len(library.proofs)} proof locations and "
          f"{len(library.modules)} complete Lean modules ({library.line_count:,} source lines).")


def generate(work):
    from reader import Reader
    markers = build.markers(work)
    expected = paper_map.render(markers[0])
    require((ROOT/"lean/COVERAGE.md").read_text() == expected, "Refresh lean/COVERAGE.md first")
    require((ROOT/build.PDF).read_bytes() == (work/"article.pdf").read_bytes(),
            "The supplied PDF differs from the checked paper")
    library, meta = Library(markers), metadata()
    reader = Reader(markers, build.PDF, meta, library)
    letter = reader.render(header("letter", meta["title"],
        "Annotated article with equations, local notes and links to the Lean proofs.", meta["author"]))
    library.add_context(reader)
    pages = {
        "index.html": home(library, meta),
        "letter.html": letter,
        "lean.html": library.render(header("lean", "Lean proof explorer · Hyperbolic cross",
            "Find a result in the article, inspect its Lean source and follow its imports.", meta["author"]),build.PDF),
    }
    validate(pages, reader, library)
    return {name: page.strip()+"\n" for name, page in pages.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use only cached Tectonic resources")
    parser.add_argument("--check", action="store_true", help="compare generated pages without writing")
    args = parser.parse_args()
    with build.compiled(args.offline) as work:
        pages = generate(work)
    for name, result in pages.items():
        path = ROOT/name
        if args.check:
            require(path.is_file() and path.read_text()==result, "Regenerate "+name)
            print("Matched", name)
        else:
            path.write_text(result)
            print("Built", name)


if __name__ == "__main__":
    main()
