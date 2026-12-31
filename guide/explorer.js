/* All Lean source and the cross-references are embedded for file:// operation. */
(() => {
  'use strict';
  const $ = id=>document.getElementById(id);
  const {modules, groups, paper, links, root, pdf}=JSON.parse($('library').textContent);
  const byName=new Map(), byModule=new Map(), dependents=new Map();
  const narrow=matchMedia('(max-width: 860px)');
  const normalize=s=>s.normalize('NFKC').toLowerCase().replaceAll(root.toLowerCase()+'.','').replace(/[_.:,()\-]+/g,' ').replace(/\s+/g,' ').trim();
  const escape=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
  const index=$('matches'), search=$('find'), area=$('area'), only=$('only');
  let current, visibleCode, activeLine, listClosed=false, timer, firstHit, ordered=[];
  const selectedLabel = item => item.name || item.tag+'-L'+item.line;
  const showStatus = label=>{
    out('toast',label);$('toast').hidden=false;
    clearTimeout(timer);timer=setTimeout(()=>{$('toast').hidden=true;},2200);
  };
  function out(id,value){$(id).textContent=value;}
  function make(tag, label, cls) {
    const n=document.createElement(tag);
    if(label!=null) n.textContent=label;
    if(cls) n.className=cls;
    return n;
  }
  function link(label, href, box, cls) {
    const a=make('a',label,cls);
    a.href=href; box.append(a); return a;
  }
  // Provide both a compact declaration search and a second pass over the
  // actual proof text. Exact names come first, even when used in many proofs.
  for(const [tag,m] of Object.entries(modules)){
    m.rows=m.source.replace(/\n$/,'').split('\n');
    m.index=normalize(tag+' '+m.title+' '+groups[m.topic]);
    m.members=Object.entries(m.proofs).map(([name,line])=>({name,line,tag,refs:links[name]||[]}));
    m.lookup=new Map(m.members.map(item=>[item.line,item]));
    for(const entry of m.members){
      const {line,name,refs}=entry;
      let end=line;
      while(end<m.rows.length && (/^\s/.test(m.rows[end])||!m.rows[end].trim()||/^where\b/.test(m.rows[end]))) end++;
      const body=m.rows.slice(line-1,end).join('\n');
      entry.full=normalize(body);
      entry.short=normalize(name);
      entry.labels=normalize(refs.map(k=>[k,paper[k].label,paper[k].title].join(' ')).join(' '));
      entry.details=normalize(refs.map(k=>paper[k].note).join(' '));
      entry.doc=(m.rows.slice(Math.max(0,line-12),line-1).join('\n').match(/\/--\s*((?:(?!-\/)[\s\S])*?)\s*-\/\s*$/)||[])[1];
      byName.set(name,entry);
    }
    byModule.set(tag,{tag,line:1,name:null,refs:[],module:true});
    for(const dep of m.imports){
      if(!dependents.has(dep))dependents.set(dep,[]);
      dependents.get(dep).push(tag);
    }
  }

  function findDestination(hash){
    const value=hash.startsWith(root+'.')?hash.slice(root.length+1):hash;
    if(byName.has(value)) return byName.get(value);
    if(byModule.has(value))return byModule.get(value);
    const match=value.match(/^([A-Za-z0-9]+)-L([1-9]\d*)$/);
    if(match&&byModule.has(match[1])&&+match[2]<=modules[match[1]].lines){
      const tag=match[1], line=+match[2];
      return modules[tag].lookup.get(line)||{tag,line,name:null,refs:[]};
    }
    return null;
  }

  function listing(open) {
    listClosed=narrow.matches&&!open;
    $('show-list').setAttribute('aria-expanded',String(!listClosed));
    out('show-list',listClosed?'Show list':'Hide list');
    index.hidden=listClosed;
  }

  function score(entry,m,terms,q) {
    if(only.checked && !entry.refs.length)return Infinity;
    if(!q)return 0;
    const ref=q.replace(/^eq /,'equation ');
    if(/^(?:theorem|lemma|proposition|corollary|equation) [a-z]?\d+$/.test(ref)){
      return entry.refs.some(key=>normalize(paper[key].label)===ref)?0:Infinity;
    }
    if(entry.short===q)return 0;
    if(entry.short.includes(q))return 1;
    if(entry.refs.some(key=>normalize(paper[key].label)===q||normalize(key)===q))return 2;
    if(terms.every(t=>entry.short.includes(t)||m.index.includes(t)||entry.labels.includes(t)))return 3;
    if(terms.every(t=>entry.short.includes(t)||entry.full.includes(t)||entry.labels.includes(t)||
                      m.index.includes(t)||entry.details.includes(t)))return 4;
    return Infinity;
  }

  function mark(scroll) {
    index.querySelectorAll('[aria-current]').forEach(a=>a.removeAttribute('aria-current'));
    if(!current)return;
    const target=current.name||current.tag;
    const a=index.querySelector('[data-dest="'+target+'"]');
    if(!a)return;
    a.setAttribute('aria-current','location');
    if(scroll&&!listClosed){
      const r=a.getBoundingClientRect(), box=index.getBoundingClientRect();
      if(r.top<box.top||r.bottom>box.bottom) index.scrollTop+=r.top-box.top-box.height*.35;
    }
  }

  function filter(scroll=false){
    const q=normalize(search.value), terms=q.split(' ').filter(Boolean);
    const numbered=/^(?:theorem|lemma|proposition|corollary|eq|equation) [a-z]?\d+$/.test(q);
    let count=0;
    const result=[];
    for(const [tag,m] of Object.entries(modules)){
      if(area.value && m.topic!==area.value)continue;
      const candidates=m.members.map(e=>({e,score:score(e,m,terms,q)}))
                        .filter(r=>r.score!==Infinity).sort((a,b)=>a.score-b.score);
      // Also show definition-only modules and modules matching a definition.
      const show=!only.checked && !numbered && (!q || terms.every(t=>m.index.includes(t)) ||
                  (!candidates.length && normalize(m.source).includes(q)));
      if(!candidates.length&&!show)continue;
      result.push({tag,m,candidates,score:normalize(tag)===q?-1:candidates[0]?.score??5});
      count+=candidates.length;
    }
    if(q)result.sort((a,b)=>a.score-b.score);
    const fragment=document.createDocumentFragment();
    ordered=[];
    firstHit=undefined;
    for(const {tag,m,candidates,score} of result){
      const group=make('div',null,'source-group');
      const heading=link(tag,'#'+tag,group,'group-name');
      heading.dataset.dest=tag;heading.title=m.title;
      heading.append(make('span',String(candidates.length)));
      ordered.push(heading);
      if(!firstHit&&(score===-1||!candidates.length))firstHit=heading;
      for(const {e} of candidates){
        const a=link(e.name,'#'+e.name,group,'proof-name');
        if(!firstHit)firstHit=a;
        a.dataset.dest=e.name;
        if(e.refs.length){
          const label=paper[e.refs[0]].label;
          a.title=label+' · '+e.name;
          a.classList.add('mapped');
        }
        ordered.push(a);
      }
      fragment.append(group);
    }
    if(!ordered.length)fragment.append(make('p','No matches. Try a shorter name or reset the filters.','no-results'));
    index.replaceChildren(fragment);
    out('total',count+' '+(count===1?'proof':'proofs')+' · '+result.length+' '+(result.length===1?'module':'modules'));
    index.scrollTop=0;mark(scroll);
  }
  function reset(){
    search.value='';area.value='';only.checked=false;listing(true);filter(true);
  }
  function filterEdit(){listing(true);filter();}
  search.addEventListener('input',filterEdit);
  area.onchange=only.onchange=filterEdit;
  $('clear').onclick=()=>{reset();search.focus();};
  $('show-list').onclick=()=>listing(listClosed);
  search.onkeydown=e=>{
    if((e.key==='Enter'||e.key==='ArrowDown')&&firstHit){
      e.preventDefault();
      if(e.key==='Enter')firstHit.click();
      else firstHit.focus();
    }
  };
  index.onkeydown=e=>{
    if(e.key==='ArrowDown'||e.key==='ArrowUp'){
      e.preventDefault();
      const i=ordered.indexOf(document.activeElement)+(e.key==='ArrowDown'?1:-1);
      (i<0?search:ordered[i])?.focus();
    }
  };
  document.addEventListener('keydown',e=>{
    if(e.metaKey||e.ctrlKey||e.altKey||e.target.matches('input,select,textarea'))return;
    if(e.key==='/'){
      e.preventDefault();listing(true);search.focus();search.select();
    }
  });
  narrow.addEventListener('change',()=>listing(!narrow.matches));

  function highlightModule(tag) {
    if(visibleCode===tag)return;
    const m=modules[tag];
    let depth=0;
    const keywords=/\b(theorem|lemma|def|structure|namespace|import|end|where|by|have|let|obtain|exact|apply|intro|inductive|abbrev|open|variable|refine|show|constructor|fun|private|noncomputable|section|simp|rw|rintro|omit|include)\b/g;
    $('lines').innerHTML=m.rows.map((row,i)=>{
      const line=i+1, marker=tag+'-L'+line;
      const comment=depth>0 || /^(\s*)(\/-|--)/.test(row);
      depth+=(row.match(/\/-/g)||[]).length-(row.match(/-\//g)||[]).length;
      const proof=m.lookup.get(line);
      const html=comment?escape(row):escape(row).replace(keywords,'<b>$1</b>');
      return `<span class="code-row${comment?' comment':''}${proof?' decl':''}" id="${marker}"><a tabindex="-1" aria-hidden="true" href="#${marker}" data-n="${line}" title="Open line ${line}"></a><span>${html||' '}</span></span>`;
    }).join('\n');
    $('source').setAttribute('aria-label',tag+'.lean, '+m.lines+' lines of Lean source');
    visibleCode=tag;
  }
  const goLine=()=>{
    if(!activeLine)return;
    const box=$('source');
    const y=activeLine.getBoundingClientRect().top-box.getBoundingClientRect().top;
    box.scrollTop+=y-48;box.scrollLeft=0;
  };
  function dependencyList(el,title,targets){
    el.replaceChildren();
    if(!targets?.length)return;
    el.append(make('h4',title+' · '+targets.length));
    const links=make('div',null,'modules');
    for(const tag of targets)link(tag,'#'+tag,links);
    el.append(links);
  }
  function choose(entry, focus) {
    const {tag,line,name,refs}=entry, m=modules[tag];
    current=entry;
    out('module-title',m.title);
    out('symbol',name || (entry.module ? tag : tag+' · line '+line));
    $('copy-name').hidden=!name;
    const context=refs.map(k=>paper[k]);
    const blurb=entry.doc || context[0]?.note || m.note || m.title;
    out('annotation',blurb.replace(/\s+/g,' ').replaceAll('`',''));
    const related=$('in-article');
    related.replaceChildren();
    for(const k of refs){
      const p=paper[k], lbl=k.startsWith('eq-')?'Eq. '+p.label.split(' ')[1]:p.label;
      link(lbl,'letter.html#'+k,related).title=p.title;
    }
    if(!refs.length)link('Article · '+groups[m.topic],'letter.html#'+m.topic,related);
    if(context[0]?.page)link('PDF p. '+context[0].page,pdf+'#page='+context[0].page,related);
    $('jump-proof').value=refs.filter(k=>/^(th|lem|cor|prop)-/.test(k)).map(k=>paper[k].names[0])[0]||'';
    $('raw').href=m.path;
    out('raw',tag+'.lean ↗');out('line-label','Line '+line+' of '+m.lines);
    $('source').dataset.module=tag;
    highlightModule(tag);
    activeLine?.classList.remove('current');
    activeLine=$(tag+'-L'+line);activeLine.classList.add('current');
    out('centre-source','Line '+line);
    goLine();
    const before=m.members.filter(p=>p.line<line).at(-1), after=m.members.find(p=>p.line>line);
    for(const [id,dest] of [['previous',before],['following',after]]){
      const el=$(id);el.disabled=!dest;el.title=dest?.name||'';
      el.onclick=()=>{if(dest)navigate(dest.name);};
    }
    out('mod-descr',m.title);
    out('description',m.note.replaceAll('`',''));
    dependencyList($('imports'),'Project imports',m.imports);
    dependencyList($('users'),'Imported by',dependents.get(tag));
    $('nearby').open=Boolean(entry.module);
    if(!index.querySelector('[data-dest="'+(name||tag)+'"]'))reset();
    if(focus && narrow.matches)listing(false);
    mark(true);
    if(focus){
      const box=$('selected').getBoundingClientRect();
      if(narrow.matches || box.top<0 || box.top>innerHeight*.45)$('selected').scrollIntoView({block:'start'});
      $('symbol').focus({preventScroll:true});
    }
  }
  function navigate(hash) {
    if(location.hash==='#'+hash)route(true);
    else location.hash=hash;
  }
  function route(focus=false){
    const hash=decodeHash();
    if(['replay','scope','content','proof-index'].includes(hash)){
      if(!current)choose(byName.get('Optimal.sampling_lower'),false);
      if(hash==='proof-index')listing(true);
      $(hash).scrollIntoView({block:'start'});
      return;
    }
    const entry=findDestination(hash);
    if(!entry&&hash)showStatus('No matching declaration. Showing the sampling lower bound.');
    choose(entry||byName.get('Optimal.sampling_lower'),focus||Boolean(hash));
  }
  function decodeHash(){
    try{return decodeURIComponent(location.hash.slice(1));}catch{return '';}
  }
  $('jump-proof').onchange=e=>{if(e.target.value){reset();navigate(e.target.value);}};
  document.addEventListener('click',e=>{
    const a=e.target.closest('a[href^="#"]');
    if(!a||e.defaultPrevented||e.metaKey||e.ctrlKey||e.shiftKey||e.altKey)return;
    if(a.hash===location.hash){
      e.preventDefault();route(true);
    }
  });
  window.addEventListener('hashchange',()=>route(true));
  $('wrap').onclick=()=>{
    const unwrapped=$('source').classList.toggle('no-wrap');
    $('wrap').setAttribute('aria-pressed',String(!unwrapped));goLine();
  };
  $('centre-source').onclick=goLine;
  async function copy(value, label) {
    try{await navigator.clipboard.writeText(value);}
    catch{
      const tmp=make('textarea');tmp.value=value;tmp.style.cssText='position:fixed;top:0;left:-6000px';
      document.body.append(tmp);tmp.select();
      let done=false;
      try{done=document.execCommand('copy');}catch{}finally{tmp.remove();}
      if(!done){showStatus('Select and copy the name or address manually.');return;}
    }
    showStatus(label);
  }
  $('copy-name').onclick=()=>copy(root+'.'+current.name,'Full Lean name copied.');
  $('link').onclick=()=>{
    const hash=current.module?current.tag:selectedLabel(current), local=location.protocol==='file:';
    copy(local?'lean.html#'+hash:new URL('#'+hash,location.href).href,
         local?'Relative proof link copied.':'Proof link copied.');
  };
  listing(true);filter();route();
  document.fonts.ready.then(goLine);
})();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=d5b47d68f503'
  js.src = 'guide/evolvion.js?v=d5b47d68f503'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
