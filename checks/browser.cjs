#!/usr/bin/env node
/* Optional integration tests. Run with Node and Playwright's Chromium.
   The browser uses a disposable, offline context and opens only local files. */
'use strict';
const assert=require('node:assert/strict');
const path=require('node:path');
const fs=require('node:fs/promises');
const {pathToFileURL}=require('node:url');
const {chromium}=require('playwright');
const root=path.resolve(__dirname,'..');
const failures=[];
const local=(name,anchor='')=>pathToFileURL(path.join(root,name+'.html')).href+(anchor?'#'+anchor:'');
const txt=async(p,id)=>p.locator('#'+id).textContent();

async function fresh(browser,width=1360,height=860,js=true) {
  const page=await browser.newPage({offline:true,viewport:{width,height},javaScriptEnabled:js,
                                    acceptDownloads:true,serviceWorkers:'block'});
  page.setDefaultTimeout(5000);
  page.on('pageerror',e=>failures.push(e.message));
  page.on('console',e=>{if(e.type()==='error')failures.push(e.text().slice(0,200));});
  page.on('request',req=>{if(!/^(?:file|blob|data):/.test(req.url()))failures.push(req.url());});
  // Keep the clipboard test separate from the operating system clipboard.
  await page.addInitScript(()=>{
    Object.defineProperty(navigator,'clipboard',{value:{writeText:async text=>{window.copied=text;}}});
  });
  return page;
}

async function open(page,file,id=''){
  await page.goto(local(file,id));
  await page.evaluate(async()=>{
    await document.fonts.ready;
    await new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve)));
  });
  const state=await page.evaluate(()=>({
    active:document.querySelector('.tg-mast nav a[aria-current="page"]')?.getAttribute('href'),
    overflow:document.documentElement.scrollWidth-innerWidth,
    missing:Array.from(document.images).filter(im=>!im.naturalWidth).map(im=>im.src)
  }));
  assert.equal(state.active,file+'.html');
  assert.ok(state.overflow<=1,file+' has horizontal overflow '+state.overflow+' at '+page.viewportSize().width);
  assert.deepEqual(state.missing,[]);
}
async function setRange(page,id,value) {
  await page.locator('#'+id).evaluate((el,n)=>{el.value=n;el.dispatchEvent(new Event('input',{bubbles:true}));},value);
}
async function symbol(page,name){
  await page.waitForFunction(t=>document.getElementById('symbol').textContent===t,name);
}

async function guide(browser){
  const page=await fresh(browser);
  await open(page,'index');
  const hash=()=>page.locator('#surface').evaluate(el=>el.toDataURL().slice(-8000));
  const originals=new Set();
  for(let i=0;i<5;i++){
    await setRange(page,'shape',i);
    assert.equal(await txt(page,'pair'),4**i+' × '+256/4**i);
    originals.add(await hash());
  }
  await page.click('#together');assert.ok(await page.locator('#shape').isDisabled());
  originals.add(await hash());
  assert.equal(originals.size,6);
  await page.click('#single');assert.ok(await page.locator('#shape').isEnabled());
  assert.equal(await txt(page,'card'),'265');
  await page.locator('#lattice').press('ArrowRight');
  assert.equal(await txt(page,'cost'),'20');
  assert.equal(await txt(page,'admission'),'Outside the cross');
  await page.locator('#lattice').click();
  assert.equal(await txt(page,'pair-value'),'(0, 0)');
  await setRange(page,'bandwidth',2);
  assert.equal(await txt(page,'card'),'21');
  await page.click('[data-reset=cross]');
  assert.equal(await txt(page,'pair-value'),'(4, 4)');
  assert.equal(await page.locator('#heat-cells rect').count(),1296);
  assert.equal(await txt(page,'weighted'),'0.9681');
  await page.locator('#heat').press('ArrowUp');
  assert.match(await txt(page,'sample-pair'),/22, 21/);
  await page.click('[data-pos="34,34"]');assert.equal(await txt(page,'centre'),'1.0001');
  await page.click('[data-pos="8,10"]');assert.equal(await txt(page,'weighted'),'0');
  await page.click('[data-reset=weights]');assert.equal(await txt(page,'centre'),'9.3482');
  await page.locator('#heat').click();
  assert.notEqual(await txt(page,'centre'),'9.3482');
  await page.selectOption('#dimension','6');await setRange(page,'eta',1);
  assert.equal(await txt(page,'loss'),'1,073,741,824');
  await page.click('[data-reset=sampling]');assert.equal(await txt(page,'loss'),'16');
  await page.locator('#power-plot').click();assert.notEqual(await txt(page,'loss'),'16');
  await setRange(page,'level',256);assert.equal(await txt(page,'level-value'),'256');
  await page.click('[data-reset=volume]');assert.equal(await txt(page,'r-high'),'8.2324');
  await page.locator('#volume-plot').click();assert.notEqual(await txt(page,'level-value'),'28');
  await page.click('#weights a[href="letter.html#prop-weight"]');
  await page.waitForSelector('#prop-weight.selected');
  await page.click('#related a[href="lean.html#Optimal.finite_obstruction"]');
  await symbol(page,'Optimal.finite_obstruction');
  await page.click('#in-article a[href="letter.html#prop-weight"]');
  await page.waitForSelector('#prop-weight.selected');
  await page.close();
  console.log('Passed surface controls, lattice, sample, curves and guide → article → proof → article.');
}

async function reader(browser) {
  const page=await fresh(browser);
  await open(page,'letter','th-volume');
  const summary=await page.evaluate(()=>{
    const map=JSON.parse(document.getElementById('explanations').textContent);
    let links=0;
    for(const [id,item] of Object.entries(map.items)){
      const el=document.getElementById(id);
      el.querySelector('.annotate').click();
      if(!el.classList.contains('selected'))throw Error('Missing selection '+id);
      if(!document.getElementById('raw-code').textContent.trim())throw Error('Missing TeX '+id);
      const note=map.topics[item.topic];
      if(document.getElementById('explain').textContent!==note.note)throw Error('Wrong note '+id);
      for(const name of note.targets){
        if(!document.querySelector('#related a[href="lean.html#'+name+'"]'))throw Error('Wrong proof '+id);
        links++;
      }
    }
    return {passages:document.querySelectorAll('.passage').length,
            claims:document.querySelectorAll('.claim').length,
            eq:document.querySelectorAll('.num').length,
            math:document.querySelectorAll('math').length,
            errors:document.querySelectorAll('merror,.math,.katex-error').length,links};
  });
  assert.equal(summary.claims,13);assert.equal(summary.eq,39);assert.equal(summary.errors,0);
  assert.ok(summary.passages>200&&summary.math>300);
  await page.selectOption('#jump','cor-power');
  await page.waitForSelector('#cor-power.selected');
  await page.fill('#equation','(A1)');await page.locator('#equation').press('Enter');
  await page.waitForSelector('#eq-moment.selected');
  await page.click('#tex summary');
  assert.match(await txt(page,'raw-file'),/moments.tex/);
  assert.match(await txt(page,'raw-code'),/label\{eq:moment\}/);
  const localNote='A test annotation with <em>literal marks</em> and η.';
  await page.fill('#note',localNote);
  await page.click('#next');assert.notEqual(await page.locator('#note').inputValue(),localNote);
  await page.click('#prev');assert.equal(await page.locator('#note').inputValue(),localNote);
  await page.click('#copy');assert.equal(await page.evaluate(()=>window.copied),'letter.html#eq-moment');
  await page.reload();
  await page.waitForSelector('#eq-moment.selected');
  assert.equal(await page.locator('#note').inputValue(),localNote);
  await page.click('#all');
  assert.equal(await page.locator('#entries p').textContent(),localNote);
  assert.equal(await page.locator('#entries em').count(),0);
  const [file]=await Promise.all([page.waitForEvent('download'),page.click('#notebook .export')]);
  const md=await fs.readFile(await file.path(),'utf8');
  assert.ok(md.includes(localNote)&&md.includes('letter.html#eq-moment'));
  assert.ok(!md.includes('file:///')&&!md.includes(root));
  await page.click('#entries a');await page.fill('#note','');
  assert.equal(await txt(page,'count'),'0');
  await page.click('#close');assert.ok(await page.locator('#panel').isHidden());
  await page.fill('#equation','999');await page.locator('#equation').press('Enter');
  assert.match(await txt(page,'toast'),/equation number/);
  await page.close();
  console.log('Passed all',summary.passages,'reader selections,',summary.math,'MathML expressions,',
              summary.links,'contextual links, notes, reload and Markdown export.');
}

async function explorer(browser) {
  const page=await fresh(browser);
  await open(page,'lean');
  assert.equal(await txt(page,'total'),'717 proofs · 98 modules');
  await page.fill('#find','Theorem 3');
  assert.equal(await txt(page,'total'),'2 proofs · 1 module');
  await page.locator('#find').press('Enter');
  await symbol(page,'Optimal.volume_law');
  await page.click('#following');await symbol(page,'Optimal.transition_divergence');
  await page.click('#previous');await symbol(page,'Optimal.volume_law');
  await page.click('#copy-name');
  assert.equal(await page.evaluate(()=>window.copied),'HyperbolicCross.Optimal.volume_law');
  await page.click('#link');
  assert.equal(await page.evaluate(()=>window.copied),'lean.html#Optimal.volume_law');
  await page.click('#wrap');
  assert.equal(await page.getAttribute('#wrap','aria-pressed'),'false');
  await page.click('#wrap');
  await page.click('#clear');await page.keyboard.press('Escape');
  await page.fill('#find','no_result_348ix');
  assert.equal(await page.locator('.no-results').count(),1);
  await page.fill('#find','HyperbolicCross.Recovery.minimax_eq');
  await page.locator('#find').press('Enter');
  await symbol(page,'Recovery.minimax_eq');
  assert.equal(await page.locator('#in-article a[href="letter.html#deterministic-errors"]').count(),1);
  await page.click('#clear');await page.selectOption('#area','app-moments');
  assert.ok(await page.locator('#matches [data-dest="Optimal.moment_law"]').count());
  await page.check('#only');
  assert.equal(await page.locator('#matches .proof-name:not(.mapped)').count(),0);
  await page.click('#clear');
  const summary=await page.evaluate(async()=>{
    const lib=JSON.parse(document.getElementById('library').textContent);
    let declarations=0, lines=0, numbered=0;
    async function route(name) {
      if(location.hash!=='#'+name)await new Promise(resolve=>{
        window.addEventListener('hashchange',()=>resolve(),{once:true});
        location.hash=name;
      });
    }
    for(const [tag,m] of Object.entries(lib.modules)) {
      await route(tag);
      const code=document.querySelectorAll('#lines .code-row');
      if(code.length!==m.lines)throw Error('Missing lines in '+tag);
      const src=m.source.replace(/\n$/,'').split('\n');
      code.forEach((row,i)=>{
        if(row.id!==tag+'-L'+(i+1))throw Error('Line number '+row.id);
        const wanted=src[i]||' ';
        if(row.lastElementChild.textContent!==wanted)throw Error('Line text '+row.id);
        lines++;
      });
      for(const [name,n] of Object.entries(m.proofs)){
        const nav=document.querySelector('#matches [data-dest="'+name+'"]');
        if(!nav||nav.hash!=='#'+name||!code[n-1].classList.contains('decl'))throw Error('Index mismatch '+name);
        await route(name);
        if(document.getElementById('symbol').textContent!==name||
           !code[n-1].classList.contains('current'))throw Error('Wrong result '+name);
        for(const target of lib.links[name]||[]){
          if(!document.querySelector('#in-article a[href="letter.html#'+target+'"]'))throw Error('Missing '+target);
        }
        declarations++;
      }
    }
    const jump=document.getElementById('jump-proof');
    for(const option of jump.options){
      if(!option.value)continue;
      jump.value=option.value;
      if(location.hash!=='#'+option.value)await new Promise(resolve=>{
        window.addEventListener('hashchange',()=>resolve(),{once:true});
        jump.dispatchEvent(new Event('change'));
      });
      if(document.getElementById('symbol').textContent!==option.value)throw Error('Missing '+option.value);
      numbered++;
    }
    return {declarations,lines,numbered};
  });
  assert.equal(summary.declarations,717);assert.equal(summary.numbered,13);
  await page.close();
  console.log('Passed search, filters, all',summary.declarations,'proof destinations,',
              summary.lines,'rendered lines and',summary.numbered,'result shortcuts.');
}

async function layouts(browser) {
  const widths=[320,375,430,768,861,911,1024,1211,1440];
  const page=await fresh(browser);
  for (const width of widths) {
    await page.setViewportSize({width,height:width<600?784:852});
    for(const name of ['index','letter','lean']) {
      const key=name==='letter'?'eq-global':name==='lean'?'Energy.mean_square_unconditional':'';
      await open(page,name,key);
      if(name==='index'){
        await page.selectOption('#dimension','6');
        await setRange(page,'eta',1);
      }
      const defects=await page.evaluate(()=>{
        const issues=[];
        const loss=document.getElementById('loss');
        if(loss){
          if(loss.scrollHeight>parseFloat(getComputedStyle(loss).lineHeight)+2 || loss.scrollWidth>loss.clientWidth+1)
            issues.push(['loss value split or clipped',loss.textContent]);
          const labels=Array.from(document.querySelectorAll('#power-plot .label'),node=>node.getBoundingClientRect());
          if(labels[0].right>=labels[1].left && labels[0].bottom>=labels[1].top)issues.push(['loss labels overlap']);
        }
        const selector='.topline,.comparison,.readings,.actions,.tg-bar,.shape-input,.tools,.inspector.open,.focus-label,.source-tools,.source-steps,.jumpbox,.heading,.formula';
        for(const box of document.querySelectorAll(selector)){
          if(box.clientWidth&&box.scrollWidth>box.clientWidth+2)issues.push([box.className,box.clientWidth,box.scrollWidth]);
        }
        return issues;
      });
      assert.deepEqual(defects,[],name+' at '+width+'px '+JSON.stringify(defects));
    }
  }
  await page.setViewportSize({width:390,height:844});
  await open(page,'lean','Recovery.minimax_eq');
  await page.click('#show-list');
  await page.fill('#find','Optimal.dimension_height');
  await page.locator('#matches [data-dest="Optimal.dimension_height"]').click();
  await symbol(page,'Optimal.dimension_height');
  assert.ok(await page.locator('#matches').isHidden());
  await page.click('#in-article a[href="letter.html#eq-dimension"]');
  await page.waitForSelector('#eq-dimension.selected');
  await page.click('#close');
  assert.ok(await page.locator('#inspector').isHidden());
  await page.close();
  const fallback=await fresh(browser,1280,800,false);
  await fallback.goto(local('letter'));
  assert.equal(await fallback.locator('.claim').count(),13);
  assert.equal(await fallback.locator('.num').count(),39);
  await fallback.goto(local('lean'));assert.equal(await fallback.locator('noscript li').count(),13);
  await fallback.close();
  console.log('Passed three pages at widths',widths.join(', '),'and no-script reading.');
}

(async()=>{
  const browser=await chromium.launch({executablePath:process.env.PW_HC_CHROME||undefined,headless:true});
  try {
    console.log('Offline Chromium',browser.version());
    for(const test of [guide,reader,explorer,layouts]){
      if(process.argv.length===2||process.argv.slice(2).includes(test.name))await test(browser);
    }
    assert.deepEqual(failures,[]);
    console.log('No script errors or network requests.');
  }finally{await browser.close();}
})().catch(err=>{console.error(err);process.exitCode=1;});
