/* Passage references and private annotations. All state stays local. */
(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const map = JSON.parse($('explanations').textContent);
  const papers=map.items, ids=Object.keys(papers);
  for(const id of ids) Object.assign(papers[id],map.topics[papers[id].topic]);
  const key = 'hyperbolic-cross-sampling:'+map.file+':notes:v1';
  const mobile = window.matchMedia('(max-width: 940px)');
  const toc = [...document.querySelectorAll('.contents a')];
  let selected, lastFocus, timer, notes = Object.create(null), durable = true;
  try {
    const saved = JSON.parse(localStorage.getItem(key) || '{}');
    for (const [id, value] of Object.entries(saved)) {
      if (/^[\w-]+$/.test(id) && typeof value === 'string') notes[id] = value;
    }
  } catch { durable = false; }

  function toast(message) {
    $('toast').textContent = message;
    $('toast').hidden = false;
    clearTimeout(timer);
    timer = setTimeout(() => { $('toast').hidden = true; }, 2450);
  }
  function link(label, url, box = $('related')) {
    const a = document.createElement('a');
    a.textContent = label;
    a.href = url;
    box.append(a);
    return a;
  }
  function path(id) {
    return location.protocol === 'file:' ? map.file+'#'+id : new URL('#'+id,location.href).href;
  }
  function remember(id) {
    try { history.replaceState(null, '', '#'+id); } catch { /* Local previews may restrict history. */ }
  }
  function updateNotes() {
    const n = Object.keys(notes).length;
    $('count').textContent = n;
    document.querySelectorAll('.export').forEach(button => {button.disabled = !n;});
    if (!durable) $('storage').textContent = 'Browser storage unavailable. Export notes before leaving this page.';
    $('status').textContent = durable ?
      (notes[selected] ? 'Saved privately in this browser.' : 'Only visible in this browser. Export to keep a copy.') :
      'Session only. Export before leaving this page.';
  }
  function storeNote() {
    if (!selected) return;
    if ($('note').value.trim()) notes[selected] = $('note').value;
    else delete notes[selected];
    $(selected).classList.toggle('saved', !!notes[selected]);
    try { localStorage.setItem(key,JSON.stringify(notes)); durable = true; }
    catch { durable = false; }
    updateNotes();
  }

  function openPassage(id, scroll=false, changeURL=true) {
    if (!Object.hasOwn(papers, id)) return;
    if (selected) $(selected).classList.remove('selected');
    selected = id;
    const item = papers[id], element = $(id), pos = ids.indexOf(id);
    element.classList.add('selected');
    $('inspector').classList.add('open');
    $('intro').hidden = true; $('panel').hidden = false;
    $('location').textContent = item.label; $('location').href = '#'+id;
    $('about').textContent = item.title;
    $('explain').textContent = item.note;
    $('related').replaceChildren();
    if (item.demo) link('Interactive example →','index.html#'+item.demo);
    const proofLink = (name,box) => link(name==='replay'?'Replay the proofs':name==='HyperbolicCross'?'Lean library':name,'lean.html#'+name,box);
    const targets=item.targets;
    if (targets.length) {
      const first=proofLink(targets[0]);
      if (targets[0]!=='replay' && targets[0]!=='HyperbolicCross') first.textContent='Lean · '+targets[0];
      if (targets.length>1) {
        const details=document.createElement('details'), summary=document.createElement('summary');
        summary.textContent='More proof links ('+(targets.length-1)+')';
        details.append(summary);
        for(const target of targets.slice(1)) proofLink(target,details);
        $('related').append(details);
      }
    }
    const label=item.exact?'Paper PDF':'Section start in PDF';
    link(label+' · page '+item.page, map.pdf+'#page='+item.page);
    $('tex').open=false;
    $('raw-file').textContent=item.source+' · '+(item.start===item.end?'line '+item.start:'lines '+item.start+'–'+item.end);
    $('raw-file').href=item.source;
    $('raw-code').textContent=map.sources[item.source].split('\n').slice(item.start-1,item.end).join('\n');
    $('note').value = notes[id] || '';
    updateNotes();
    $('prev').disabled = pos===0; $('next').disabled = pos===ids.length-1;
    $('inspector').scrollTop = 0;
    if (changeURL) remember(id);
    if (scroll || (mobile.matches && element.getBoundingClientRect().bottom > innerHeight*.42)) {
      element.scrollIntoView({block:mobile.matches?'start':'center'});
    }
  }

  function closePanel(focus=false, reset=true) {
    if (!selected) return;
    $(selected).classList.remove('selected');
    if (reset) remember(papers[selected].section);
    selected = undefined;
    $('inspector').classList.remove('open');
    $('intro').hidden = false; $('panel').hidden = true;
    if (focus && lastFocus) lastFocus.focus({preventScroll:true});
  }
  function route() {
    const id = location.hash.slice(1);
    if (Object.hasOwn(papers,id) && id!=='abstract') openPassage(id,false,false);
    else closePanel(false,false);
  }
  const equations = new Map(ids.flatMap(id=>{
    const number=papers[id].label.match(/^Equation \(([A-Z]?\d+)\)$/);
    return number?[[number[1],id]]:[];
  }));
  $('equation-jump').onsubmit = event => {
    event.preventDefault();
    const key=$('equation').value.trim().toUpperCase().replace(/^\((.*)\)$/,'$1');
    const id=equations.get(key);
    if (!id) {
      toast('Enter an equation number such as 23 or A1.');
      return;
    }
    lastFocus=$('equation');
    if(location.hash!=='#'+id) location.hash=id;
    openPassage(id,true,false);
    $('equation').blur();
  };
  $('note').addEventListener('input',storeNote);
  $('prev').onclick = () => openPassage(ids[ids.indexOf(selected)-1],true);
  $('next').onclick = () => openPassage(ids[ids.indexOf(selected)+1],true);
  $('close').onclick = () => closePanel(true);
  $('location').onclick = e => { e.preventDefault(); $(selected).scrollIntoView({block:'start'}); };
  document.querySelector('article').addEventListener('click',event => {
    const node = event.target.closest('.passage');
    if (!node || event.target.closest('a') || (window.getSelection()?.toString() && !event.target.closest('button'))) return;
    lastFocus = node.querySelector('.annotate');
    openPassage(node.id);
    if (event.detail === 0) $('close').focus({preventScroll:true});
  });
  document.addEventListener('keydown',e => {
    if (e.key==='Escape' && !document.querySelector('dialog[open]')) closePanel(true);
  });
  window.addEventListener('hashchange', route);
  $('jump').onchange = e => {
    const target = e.target.value;
    location.hash = target;
    if ($(target)) $(target).scrollIntoView({block:'start'});
    if (Object.hasOwn(papers,target) && target !== 'abstract') openPassage(target);
    else closePanel(false,false);
  };
  document.querySelectorAll('.dismiss').forEach(btn => btn.onclick = () => btn.closest('dialog').close());
  const orderedNotes = () => Object.keys(notes).sort((a,b) => ids.indexOf(a)-ids.indexOf(b));
  function describe(id) {
    const p = papers[id];
    return p ? p.label+' — '+p.title : 'Previous passage · '+id;
  }
  $('all').onclick=() => {
    const area = $('entries');
    area.replaceChildren();
    if (!orderedNotes().length) area.textContent = 'Select a passage and write a note to start your review.';
    orderedNotes().forEach(id => {
      const row = document.createElement('section');
      if (Object.hasOwn(papers,id)) link(describe(id),'#'+id,row).onclick = e => {
        e.preventDefault(); $('notebook').close(); openPassage(id,true);
      };
      else row.textContent = describe(id);
      const note = document.createElement('p'); note.textContent=notes[id];
      row.append(note); area.append(row);
    });
    $('notebook').showModal();
  };
  document.querySelectorAll('.export').forEach(btn => btn.onclick = () => {
    const body = ['# '+$('paper-title').textContent, document.querySelector('.heading .small').textContent, 'Private review notes'];
    for (const id of orderedNotes()) body.push('## '+describe(id), path(id), notes[id]);
    const url = URL.createObjectURL(new Blob([body.join('\n\n')+'\n'], {type:'text/markdown;charset=utf-8'}));
    const a=document.createElement('a');
    a.href=url; a.download='hyperbolic-cross-sampling-notes.md';
    document.body.append(a); a.click(); a.remove(); setTimeout(()=>URL.revokeObjectURL(url),2000);
  });

  async function copy(value) {
    try { await navigator.clipboard.writeText(value); return true; }
    catch {
      const tmp = document.createElement('textarea');
      tmp.value = value; tmp.style.cssText='position:fixed;top:0;left:-5000px';
      (document.querySelector('dialog[open]') || document.body).append(tmp);
      tmp.select();
      let done=false;
      try { done=document.execCommand('copy'); } finally { tmp.remove(); }
      return done;
    }
  }
  $('copy').onclick = async () => {
    const ok=await copy(path(selected));
    toast(ok ? (location.protocol==='file:'?'Relative passage link copied.':'Passage link copied.') : 'Copy the address from the location bar.');
  };
  function progress() {
    const extent=document.documentElement.scrollHeight-innerHeight;
    $('progress').style.width=100*Math.min(1,Math.max(0,scrollY/Math.max(1,extent)))+'%';
    let active=toc[0];
    for(const a of toc) if($(a.hash.slice(1)).getBoundingClientRect().top<=115) active=a;
    if(scrollY >= extent-2) active=toc[toc.length-1];
    if(document.body.classList.contains('past-mast') !== (scrollY>70)) document.body.classList.toggle('past-mast',scrollY>70);
    for(const a of toc) {
      if(a===active) a.setAttribute('aria-current','location');
      else a.removeAttribute('aria-current');
    }
    if(document.activeElement!==$('jump')) $('jump').value=active.hash.slice(1);
    const parent=active.parentNode;
    if(active.offsetTop<parent.scrollTop || active.offsetTop+active.offsetHeight>parent.scrollTop+parent.clientHeight)
      parent.scrollTop=Math.max(0,active.offsetTop-parent.clientHeight/2);
  }
  for(const id of ids) if(notes[id]) $(id).classList.add('saved');
  // The number stays visible while long formulae scroll within their column.
  // Prefer a small size reduction if the entire formula will fit that way.
  const displays = document.querySelectorAll('.display');
  function layoutMath() {
    for (const d of displays) d.style.removeProperty('font-size');
    const fit = Array.from(displays, d => d.clientWidth / d.scrollWidth);
    displays.forEach((d,i)=> {
      if (fit[i]<1 && fit[i]>.83) d.style.fontSize=(fit[i]-.012)+'em';
    });
    const extra = Array.from(displays,d=>d.scrollWidth>d.clientWidth+1);
    displays.forEach((d,i)=> {
      d.closest('.passage').classList.toggle('wide',extra[i]);
      d.tabIndex=extra[i]?0:-1;
    });
  }
  let layoutScheduled;
  function fitWhenReady() {
    cancelAnimationFrame(layoutScheduled);
    layoutScheduled=requestAnimationFrame(layoutMath);
  }
  window.addEventListener('resize',fitWhenReady);
  document.fonts.ready.then(fitWhenReady);
  layoutMath();
  updateNotes(); route(); progress();
  window.addEventListener('load',progress);
  window.addEventListener('scroll',progress,{passive:true});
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
