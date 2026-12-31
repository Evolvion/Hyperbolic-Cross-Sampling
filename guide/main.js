/* Local, deterministic illustrations. The plots never request external data. */
(() => {
  'use strict';
  const M = window.CrossMath;
  const $ = id => document.getElementById(id);
  const out = (id, value) => { $(id).textContent = String(value); };
  const nfmt = (v, p = 3) => v.toLocaleString('en-US', {maximumFractionDigits:p});
  const fix = (x, p = 2) => +x.toFixed(p);
  const clamp = (x, lo, hi) => Math.min(hi, Math.max(lo, x));
  const reset = (key, fn) => { document.querySelector('[data-reset="'+key+'"]').onclick = fn; };
  const teal = '#006d71', rust = '#ad431d', violet = '#5e588e';
  const text = (x, y, value, anchor = 'middle', cls = '') =>
    `<text x="${fix(x)}" y="${fix(y)}" class="${cls}" text-anchor="${anchor}">${value}</text>`;
  const line = (x1, y1, x2, y2, cls = 'grid') =>
    `<line x1="${fix(x1)}" y1="${fix(y1)}" x2="${fix(x2)}" y2="${fix(y2)}" class="${cls}"/>`;
  const dot = (x, y, color, radius = 5) =>
    `<circle cx="${fix(x)}" cy="${fix(y)}" r="${radius}" fill="${color}" stroke="white" stroke-width="2"/>`;
  const expNumber = v => {
    if (v === 0) return '0';
    if (v >= .001 && v < 1e5) return nfmt(v, v < .01 ? 6 : 4);
    const [m, e] = v.toExponential(2).split('e');
    return `${m} × 10<sup>${Number(e).toString().replace('-','−')}</sup>`;
  };

  // Orthographic projection of a true tensor-product surface. Each profile is
  // sampled more densely at the central lobe, even at the 1 × 256 extremes.
  const canvas = $('surface'), ctx = canvas.getContext('2d');
  let average = false;
  function paintSurface() {
    const index = +$('shape').value, order = 4**index;
    const project = (u, v, z) => [280 + (u-v)*131, 203 + (u+v)*45 - z*148];
    const shape = (u, v) => M.surface(index, u/8, v/8, average);
    const path = (points, fill, stroke, weight=1) => {
      ctx.beginPath();
      for (const [x, y] of points) ctx.lineTo(x, y);
      if (fill) { ctx.closePath(); ctx.fillStyle = fill; ctx.fill(); }
      if (stroke) { ctx.strokeStyle = stroke; ctx.lineWidth = weight; ctx.stroke(); }
    };
    ctx.setTransform(canvas.width/560, 0, 0, canvas.height/316, 0, 0);
    ctx.clearRect(0,0,560,316);
    ctx.lineJoin = 'round';
    const halo = ctx.createRadialGradient(280, 155, 2, 280, 161, 258);
    halo.addColorStop(0, '#1b5156'); halo.addColorStop(1, '#0c333a');
    ctx.fillStyle = halo; ctx.fillRect(0,0,560,316);
    const corners = [[-1,-1],[1,-1],[1,1],[-1,1]];
    path(corners.map(([u,v]) => project(u,v,0)), '#13444a', '#548181', 1);
    // Warm peaks and cool valleys. The diagonal drawing order hides back faces.
    const blend = (a,b,t) => a.map((v,i)=>Math.round(v+(b[i]-v)*t));
    function shade(z) {
      const t = Math.sqrt(clamp(z,0,1));
      const rgb = t < .55 ? blend([16,63,69],[44,136,135],t/.55)
                        : t < .86 ? blend([44,136,135],[174,216,190],(t-.55)/.31)
                        : blend([174,216,190],[255,183,102],(t-.86)/.14);
      return 'rgb('+rgb.join(',')+')';
    }
    function coordinates(n) {
      const t = Math.max(1, Math.log2(n) - 4);
      const points = [];
      for (let i=-32;i<=32;i++) points.push(Math.sinh(t*i/32)/Math.sinh(t));
      return points;
    }
    const xs=coordinates(average?128:order), ys=coordinates(average?128:256/order);
    const mesh=xs.map(u=>ys.map(v=>{
      const z=shape(u,v);
      return {p:project(u,v,z),z};
    }));
    for (let s=0; s<=126; s++) {
      for (let i=Math.max(0,s-63); i<=Math.min(63,s); i++) {
        const j=s-i;
        const a=mesh[i][j], b=mesh[i+1][j], c=mesh[i+1][j+1], d=mesh[i][j+1];
        const z=(a.z+b.z+c.z+d.z)/4, fill=shade(z);
        path([a.p,b.p,c.p,d.p],fill,fill,1.05);
        const wire=z>.62?'rgba(26,78,78,.63)':'rgba(171,231,211,.6)';
        const weight=(s%2===0?.85:.78);
        if (j%2===0) path([a.p,b.p],null,wire,weight);
        if (i%2===0) path([a.p,d.p],null,wire,weight);
        if (i===63 || j===63) {
          const wall=(p,q,u,v,w,t)=>{
            const r=project(w,t,0), l=project(u,v,0);
            path([p.p,q.p,r,l],'#23565a','#23565a',.6);
            path([p.p,q.p],null,'#9dd1c5',.9);
            path([p.p,l],null,'#6daca3',.7);
          };
          if(i===63) wall(b,c,1,ys[j],1,ys[j+1]);
          if(j===63) wall(d,c,xs[i],1,xs[i+1],1);
        }
      }
    }
    path([project(-1,1,0),project(1,1,0),project(1,-1,0)],null,'#9dc8c2',1.25);
    for(const dir of [-1,1]) {
      const x=280+dir*148,y=264;
      ctx.fillStyle='#cae3db';ctx.font='italic 20px Georgia, serif';ctx.textAlign='center';
      ctx.fillText(dir===1?'x₂':'x₁',x,y);
    }
    const peak=project(0,0,1);
    if(average||index===2) {
      ctx.setLineDash([3,3]);
      path([[peak[0]+3,peak[1]-3],[309,27],[349,27]],null,'#f8cb98',1.15);
      ctx.setLineDash([]);
      ctx.fillStyle='#f9d1a2';ctx.textAlign='left';ctx.font='500 14px Helvetica Neue, Arial, sans-serif';
      ctx.fillText('Height 1',355,31);
    }
    ctx.beginPath();ctx.arc(...peak,3.8,0,2*Math.PI);ctx.fillStyle='#ffd199';ctx.fill();
    $('single').setAttribute('aria-pressed',String(!average));
    $('together').setAttribute('aria-pressed',String(average));
    const pair = order+' × '+256/order;
    out('pair',average?'All five':pair);
    $('shape').setAttribute('aria-valuetext',pair);
    $('shape').disabled=average;
    out('surface-note',average
      ? 'All five products reach one at the origin. Their average has the same height, with thin ridges along both axes.'
      : 'Change the widths with the slider. The two orders multiply to 256 and the maximum stays at one. Both axes run from −⅛ to ⅛.');
    canvas.setAttribute('aria-label',(average?'Mean of five products':'Product of Fejér peaks of orders '+pair)+
      ' on the square from minus one eighth to one eighth on each axis. Maximum one at the origin.');
  }
  $('shape').oninput=paintSurface;
  $('single').onclick=()=>{average=false;paintSurface();};
  $('together').onclick=()=>{average=true;paintSurface();};
  paintSurface();

  // Every draggable graphic has an equivalent keyboard control. Coordinates
  // are converted through the SVG transform so the plots work at any zoom.
  function picker(svg, set, step) {
    const point = e => {
      const t=svg.getScreenCTM();
      if(!t) return;
      const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(t.inverse());
      set(p.x,p.y);
    };
    svg.addEventListener('pointerdown', e=>{
      if(!e.isPrimary || e.button!==0) return;
      svg.setPointerCapture(e.pointerId);
      point(e);
    });
    svg.addEventListener('pointermove',e=>{
      if(e.isPrimary && svg.hasPointerCapture(e.pointerId)) point(e);
    });
    if(step) svg.addEventListener('keydown',e=>{
      const delta={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,1],ArrowDown:[0,-1]}[e.key];
      if(!delta) return;
      e.preventDefault();step(...delta);
    });
  }
  let k1=4, k2=4, unit;
  function chooseFrequency(x,y) {
    const n=+$('bandwidth').value;
    k1=clamp(Math.round(x),-n,n); k2=clamp(Math.round(y),-n,n);
    const cost=M.cost(k1,k2), px=196+unit*k1, py=196-unit*k2;
    $('probe-lines').setAttribute('d',`M196 ${py}H${px}V196`);
    $('probe').setAttribute('transform',`translate(${px} ${py})`);
    out('pair-value',`(${k1}, ${k2})`);out('cost',cost);
    out('admission',cost<=n?'Inside the cross':'Outside the cross');
    $('admission').classList.toggle('out',cost>n);
    $('lattice').setAttribute('aria-label',`Selected frequency (${k1}, ${k2}), cost ${cost}, ${cost<=n?'inside':'outside'} the cross for N = ${n}.`);
  }
  function drawLattice(){
    const n=+$('bandwidth').value, points=M.lattice(n);
    unit=161/n;
    out('n-value',n);out('card',nfmt(points.length));out('square',nfmt((2*n+1)**2));
    const axes=['<g stroke="#d7e5e2" fill="none">'];
    const step = n>16?8:n>8?4:n>4?2:1;
    for(let i=step;i<n;i+=step) for(const sign of [-1,1]) {
      const v=196+sign*i*unit;
      axes.push(line(v,35,v,357),line(35,v,357,v));
    }
    axes.push('</g><path stroke="#94b7b3" d="M22 196H370M196 22V370"/>');
    for(const sign of [-1,1]) {
      const v=196+sign*161, label=sign<0?'−'+n:n;
      axes.push(text(v,380,label),text(25,392-v+4,label,'end'));
    }
    axes.push(text(377,201,'k₁'),text(196,15,'k₂'));
    $('axes').innerHTML=axes.join('');
    const r=fix(Math.min(5.3,unit*.351));
    $('dots').setAttribute('d',points.map(([x,y])=>{
      const cx=fix(196+unit*x),cy=fix(196-unit*y);
      return `M${fix(cx-r)} ${cy}a${r} ${r} 0 1 0 ${2*r} 0a${r} ${r} 0 1 0 ${-2*r} 0`;
    }).join(''));
    chooseFrequency(k1,k2);
  }
  picker($('lattice'),(x,y)=>chooseFrequency((x-196)/unit,(196-y)/unit),(a,b)=>chooseFrequency(k1+a,k2+b));
  $('bandwidth').oninput=drawLattice;
  reset('cross',()=>{$('bandwidth').value=16;k1=k2=4;drawLattice();});
  drawLattice();

  // This is the same 36 × 36 grid and colour scale as checks/figure.py.
  const heatX=44, heatY=12, tile=8.5, side=36*tile;
  let b1=22,b2=20;
  const heatColour=t=>'rgb('+[240,246,244].map((x,i)=>Math.round(x+([0,86,87][i]-x)*t/15)).join(',')+')';
  function paintHeat() {
    const cells=[],axes=[];
    for(let i=1;i<=36;i++) for(let j=1;j<=36;j++){
      const v=M.sum(M.layer(i,j));
      cells.push(`<rect x="${heatX+(i-1)*tile}" y="${heatY+(36-j)*tile}" width="${tile}" height="${tile}" fill="${heatColour(v)}"/>`);
    }
    for(const i of [1,6,12,18,24,30,36]){
      axes.push(text(heatX+(i-.5)*tile,336,i),text(35,heatY+(36.5-i)*tile+4,i,'end'));
    }
    axes.push(text(198,355,'First level b₁'),text(10,166,'b₂'),
      '<rect x="366" y="44" width="12" height="232" fill="url(#scale)"/>', text(372,32,'F'));
    for(const i of [0,5,10,15]) axes.push(text(383,280-i/15*232,i,'start'));
    $('heat-cells').innerHTML=cells.join('');$('heat-axes').innerHTML=axes.join('');
    $('diagonal').setAttribute('d',`M${heatX} ${heatY+9*tile}l${27*tile} ${27*tile}`);
  }
  function chooseSample(i,j){
    b1=clamp(Math.round(i),1,36); b2=clamp(Math.round(j),1,36);
    const v=M.observations(b1,b2);
    $('sample-mark').setAttribute('transform',`translate(${heatX+(b1-.5)*tile} ${heatY+(36.5-b2)*tile})`);
    out('sample-pair',`(b₁, b₂) = (${b1}, ${b2})`);
    $('layer-value').innerHTML='F = '+expNumber(v.total);
    $('raw').innerHTML=expNumber(v.raw);$('weighted').innerHTML=expNumber(v.weighted);
    out('centre',nfmt(v.centre,4));
    const nonzero=v.weights.filter(w=>w<1-1e-12).length;
    out('weight-note',nonzero
      ? `The weights reduce ${nonzero} peaks. At the centre, ${nfmt(100*v.centre/15,1)}% of the original height remains.`
      : 'At most one peak is visible here. With no overlap all 15 weights remain one.');
    for(const el of document.querySelectorAll('[data-pos]')) el.setAttribute('aria-pressed',String(el.dataset.pos===b1+','+b2));
    $('heat').setAttribute('aria-label',`Levels ${b1} and ${b2}. Sum ${nfmt(v.total,5)}, weighted square sum ${nfmt(v.weighted,5)}.`);
  }
  document.querySelectorAll('[data-pos]').forEach(el=>{el.onclick=()=>chooseSample(...el.dataset.pos.split(',').map(Number));});
  picker($('heat'),(x,y)=>chooseSample((x-heatX)/tile+.5,36.5-(y-heatY)/tile),
    (x,y)=>chooseSample(b1+x,b2+y));
  paintHeat();chooseSample(b1,b2);reset('weights',()=>chooseSample(22,20));

  // Sample order and missing volume are separate asymptotic comparisons.
  const left=65,right=448,top=32,bottom=226,width=right-left,height=bottom-top;
  const px = v=>left+width*v;
  const py = v=>bottom-height*v;
  function paintPower(){
    const d=+$('dimension').value, eta=+$('eta').value/64;
    const h=d-1, factor=M.loss(d,eta);
    const x=px(1+Math.log2(eta)/6), y=py(Math.log2(factor)/30);
    const layers=[text(left,18,'Loss scale','start','label'),text(right,265,'Extra exponent η','end')];
    for(let i=0;i<=6;i++){
      const tx=px(i/6), ty=py(i/6);
      layers.push(line(tx,top,tx,bottom), line(left,ty,right,ty),
        text(tx,bottom+20,i===6?'1':'1/'+2**(6-i)),
        text(left-10,ty+4, i===0?'1':'2'+superscript(5*i),'end'));
    }
    for(let other=1;other<=5;other++){
      if(other===h) continue;
      layers.push(`<path d="M${left} ${py(other/5)}L${right} ${bottom}" stroke="#cbdedb" style="stroke-width:1.55"/>`);
    }
    const label='× '+nfmt(factor,2);
    layers.push(`<path d="M${left} ${py(h/5)}L${right} ${bottom}" stroke="${teal}"/>`,
      line(left,y,x,y,'ruler'),line(x,y,x,bottom,'ruler'), dot(x,y,rust,6),
      text(x>px(.7)?x-14:y<52?Math.max(x+14,left+90):x+14,y-13,label,x>px(.7)?'end':'start','label'));
    $('power-plot').innerHTML=layers.join('');
    const exponent=nfmt(1+eta,6);
    out('eta-value',nfmt(eta,6));
    $('samples').innerHTML=`⌊<i>N</i><sup>${exponent}</sup>⌋`;
    $('mass').innerHTML=`<i>N</i><sup>−${exponent}</sup>`;
    out('loss',nfmt(factor,3));
    out('power-note',`In dimension ${d}, halving η multiplies the loss scale by ${2**h}.`);
    $('power-plot').setAttribute('aria-label',`At dimension ${d} and exponent ${eta}, the asymptotic factor is ${nfmt(factor)}.`);
  }
  function superscript(n){
    return String(n).split('').map(v=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[Number(v)]).join('');
  }
  for(const id of ['dimension','eta']) $(id).oninput=paintPower;
  reset('sampling',()=>{$('dimension').value=3;$('eta').value=16;paintPower();});
  picker($('power-plot'),x=>{$('eta').value=Math.round(2**(6*clamp((x-left)/width,0,1)));paintPower();});
  paintPower();

  function paintVolume(){
    const L=+$('level').value, v=M.volumes(L);
    const layers=[text(left,18,'Volume ratio ρ','start','label'),text(right,265,'Dyadic level L','end')];
    const x=l=>px((l-4)/252), y=r=>py((Math.log2(r)+3)/9);
    for(const l of [4,32,64,96,128,160,192,224,256]){
      layers.push(line(x(l),top,x(l),bottom),text(x(l),bottom+20,l));
    }
    for(const r of [.125,.25,.5,1,2,4,8,16,32,64]){
      const tick=r<1?'1/'+1/r:r;
      layers.push(line(left,y(r),right,y(r)),text(left-10,y(r)+4,tick,'end'));
    }
    const colors=[teal,violet,rust];
    const trace=[[],[],[]];
    for(let l=4;l<=256;l++){
      M.volumes(l).ratios.forEach((r,j)=>trace[j].push((l===4?'M':'L')+fix(x(l))+' '+fix(y(r))));
    }
    trace.forEach((curve,j)=>layers.push(`<path d="${curve.join('')}" stroke="${colors[j]}"${j===1?' stroke-dasharray="6 6"':''}/>`));
    layers.push(line(x(L),top,x(L),bottom,'ruler'));
    v.ratios.forEach((r,i)=>layers.push(dot(x(L),y(r),colors[i])));
    $('volume-plot').innerHTML=layers.join('');
    out('level-value',L);
    $('vol-n').innerHTML='2<sup>'+L+'</sup>';
    for(const key of ['small','mid','high']) $('vol-'+key).innerHTML=expNumber(v[key]);
    out('r-small',nfmt(v.ratios[0],4));out('r-high',nfmt(v.ratios[2],4));
    out('vol-note',`At L = ${L}, J = ${nfmt(v.J,4)}. A volume of L/N is ${nfmt(v.ratios[2],2)} times the reference scale.`);
    $('volume-plot').setAttribute('aria-label',`For dyadic level ${L}, the three volume ratios are ${v.ratios.map(r=>nfmt(r,4)).join(', ')}.`);
  }
  $('level').oninput=paintVolume;
  reset('volume',()=>{$('level').value=28;paintVolume();});
  picker($('volume-plot'),x=>{$('level').value=4+Math.round(252*clamp((x-left)/width,0,1));paintVolume();});
  paintVolume();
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
