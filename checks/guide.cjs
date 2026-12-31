#!/usr/bin/env node
/* Independent numerical and source-integrity checks for the offline guide. */
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const M = require('../guide/math.js');
const read = file=>fs.readFileSync(path.resolve(__dirname,'..',file),'utf8');

function near(a,b,epsilon=1e-11){
  assert.ok(Number.isFinite(a) && Math.abs(a-b) <= epsilon*Math.max(1,Math.abs(b)), a+' differs from '+b);
}

// Geometric sum in the paper, evaluated as a direct sum of characters.
function directPeak(n,x) {
  let re=0, im=0;
  for(let k=0;k<n;k++){
    re+=Math.cos(2*Math.PI*k*x);
    im+=Math.sin(2*Math.PI*k*x);
  }
  return (re*re+im*im)/(n*n);
}
for(let u=0;u<=4;u++){
  const n=4**u;
  near(M.surface(u,0,0),1);
  for(let i=-16;i<=16;i++)for(let j=-16;j<=16;j++){
    const x=i/129, y=j/129;
    const z=M.surface(u,x,y);
    near(z,directPeak(n,x)*directPeak(256/n,y));
    near(z,M.surface(4-u,y,x));
    near(M.surface(u,x,y,true),M.sum([0,1,2,3,4].map(a=>M.surface(a,x,y)))/5);
    assert.ok(z>=0 && z<=1+1e-12);
  }
}
for(let n=2;n<=32;n++){
  const points=M.lattice(n), actual=new Set(points.map(p=>p.join(',')));
  assert.equal(points.length,actual.size);
  for(let x=-n;x<=n;x++)for(let y=-n;y<=n;y++){
    const expected=Math.max(1,Math.abs(x),Math.abs(y),Math.abs(x*y));
    assert.equal(M.cost(x,y),expected);
    assert.equal(actual.has(x+','+y),expected<=n);
  }
}
assert.equal(M.lattice(16).length,265);
console.log('Matched five Fejér surfaces against direct Fourier sums and all 31 lattice budgets.');

// Compare all 1296 colours with the supplied vector figure. Check the
// weights independently, using the single-observation row p_i(F-p_i).
const colours=[...read('guide/peaks-levels.svg').matchAll(/<rect .*?fill="(#[0-9a-f]{6})"/g)].map(t=>t[1]);
assert.ok(colours.length>=36**2);
let largest=0;
for(let i=1;i<=36;i++)for(let j=1;j<=36;j++){
  const p=M.layer(i,j), r=M.observations(i,j);
  near(r.total,M.observations(j,i).total);
  near(r.raw,p.reduce((s,v)=>s+v*v,0));
  const weights=p.map(v=>1/(1+v*(r.total-v)));
  near(r.centre,M.sum(weights));
  near(r.weighted,M.sum(weights.map((c,k)=>c*p[k]**2)));
  assert.ok(r.weights.every(w=>w>0 && w<=1));
  assert.ok(r.weighted<=1+1e-12 && r.weighted<=r.raw+1e-12);
  assert.ok(r.centre<=15+1e-12 && r.total>=0 && r.total<=15+1e-12);
  largest=Math.max(largest,r.weighted);
  const rgb=[240,246,244].map((x,k)=>Math.round(x+([0,86,87][k]-x)*r.total/15));
  assert.equal('#'+rgb.map(v=>v.toString(16).padStart(2,'0')).join(''),colours[(i-1)*36+j-1]);
}
console.log('Matched all 1,296 cells of Figure 1. Largest weighted sample value',largest.toFixed(9));

for(let d=2;d<=6;d++)for(let i=1;i<=64;i++){
  const eta=i/64;
  near(M.loss(d,eta),Math.exp((1-d)*Math.log(eta)));
  near(M.loss(d,eta/2)/M.loss(d,eta),2**(d-1));
}
for(let level=4;level<=256;level++){
  const {ratios,N,J,small,mid,high}=M.volumes(level);
  assert.ok(0<small && small<mid && mid<high && high<1);
  near(Math.log2(N),level);near(J,Math.log1p(level+1));
  [small,mid,high].forEach((b,i)=>near(ratios[i],N*b/J));
}
console.log('Checked 320 sampling choices and 253 missing-volume comparisons.');

function payload(file,id) {
  const html=read(file), start='<script id="'+id+'" type="application/json">';
  assert.equal(html.split(start).length,2);
  return JSON.parse(html.split(start)[1].split('</script>')[0]);
}
const reader=payload('letter.html','explanations'), lean=payload('lean.html','library');
for(const [file,src] of Object.entries(reader.sources))assert.equal(read(file),src);
for(const [key,item] of Object.entries(reader.items)){
  const src=reader.sources[item.source].split('\n').slice(item.start-1,item.end).join('\n');
  assert.ok(src.trim()&&reader.topics[item.topic]&&item.page>=1&&item.page<=9,key);
  if(item.exact&&key!=='abstract')assert.ok(src.includes('\\label{'+key.replace('-',':')+'}'),key);
}
let nProofs=0,nLines=0;
for(const [tag,m] of Object.entries(lean.modules)){
  assert.equal(m.source,read(m.path));
  const lines=m.source.replace(/\n$/,'').split('\n');
  nLines+=lines.length;
  for(const [name,line] of Object.entries(m.proofs)){
    const short=lines[line-1].match(/(?:theorem|lemma)\s+(\S+)/)[1];
    assert.ok(name===short||name.endsWith('.'+short),tag+' '+name);
    nProofs++;
    for(const key of lean.links[name]||[]){
      assert.ok(reader.items[key]&&reader.topics[key].targets.includes(name),key+' '+name);
    }
  }
}
assert.equal(Object.keys(lean.modules).length,98);
assert.equal(nProofs,717);
assert.equal(Object.keys(lean.paper).filter(t=>/^(th|cor|prop|lem)-/.test(t)).length,13);
assert.equal(Object.keys(lean.paper).filter(t=>t.startsWith('eq-')).length,39);
console.log('Matched original text and source ranges for',Object.keys(reader.items).length,'passages.');
console.log('Checked',nProofs,'declarations against',nLines,'lines of embedded source and verified return links.');
