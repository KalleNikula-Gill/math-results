#!/usr/bin/env node
"use strict";
// Reproduce the four initial domination polynomials for each marked
// seven-leaf skeleton with every unmarked edge length in {1,2,3}.
const {strict: assert} = require("node:assert");
function* seq(size, n) {
  if (!n) { yield []; return; }
  for (let i=0;i<size;i++) for (const x of seq(size,n-1)) yield [i,...x];
}
function* compositions(sum,n) {
  if(n===1) { yield [sum]; return; }
  for(let i=0;i<=sum;i++) for(const x of compositions(sum-i,n-1)) yield [i,...x];
}
function prufer(p,n) {
  if(n===1) return [];
  const d=Array(n).fill(1), e=[];
  for(const i of p) d[i]++;
  for(const i of p) {
    const j=d.indexOf(1); e.push([j,i]); d[j]--; d[i]--;
  }
  e.push(d.flatMap((v,i)=>v===1?[i]:[])); return e;
}
function adjacency(n,e) {
  const a=Array.from({length:n},()=>[]);
  for(const [i,j] of e) {a[i].push(j);a[j].push(i);}
  return a;
}
function shapeKey(a,t) {
  const f=(u,p)=>t[u]+"("+a[u].filter(v=>v!==p).map(v=>f(v,u)).sort().join("")+")";
  return a.map((_,u)=>f(u,-1)).sort()[0];
}
function skeletons(n) {
  const seen=new Map();
  for(const p of seq(n,Math.max(0,n-2))) {
    const e=prufer(p,n), a=adjacency(n,e);
    for(const t of compositions(7,n)) {
      if(t.some((d,i)=>d+a[i].length<3)) continue;
      seen.set(shapeKey(a,t),{e,t});
    }
  }
  return Array.from(seen.values());
}
function add(a,b,sgn=1) {
  const c=Array(Math.max(a.length,b.length)).fill(0);
  for(let i=0;i<a.length;i++) c[i]+=a[i];
  for(let i=0;i<b.length;i++) c[i]+=sgn*b[i];
  return c;
}
function mul(a,b) {
  const c=Array(a.length+b.length-1).fill(0);
  for(let i=0;i<a.length;i++) if(a[i]) for(let j=0;j<b.length;j++) c[i+j]+=a[i]*b[j];
  return c;
}
function fold(s,[A,B,C]) {
  return [mul(s[0],add(add(A,B),C)), mul(s[1],add(A,B)), mul(s[2],B)];
}
function finish([a,b,c]) { return [[0,...a],add(b,c,-1),c]; }
const paths = [null,[[0,1],[0],[1]]];
for(let i=2;i<=3;i++) paths[i]=finish(fold([[1],[1],[1]],paths[i-1]));
function roots(e,t,mark,lengths,pend) {
  const adj=Array.from({length:t.length},()=>[]);
  e.forEach(([i,j],k)=>{adj[i].push([j,lengths[k]]);adj[j].push([i,lengths[k]]);});
  function f(u,p) {
    let s=[[1],[1],[1]];
    for(let len=1;len<=3;len++) for(let j=0;j<pend[u][len-1];j++) s=fold(s,paths[len]);
    for(const [v,l] of adj[u]) if(v!==p) {
      let z=finish(f(v,u));
      for(let j=1;j<l;j++) z=finish(fold([[1],[1],[1]],z));
      s=fold(s,z);
    }
    return s;
  }
  return f(mark,-1);
}
function modes(D,n) {
  D=D.slice(0,n+1); while(D.length<n+1) D.push(0);
  assert.equal(D[n],1); assert.equal(D[n-1],n);
  const peak=Math.max(...D), lo=D.indexOf(peak), hi=D.lastIndexOf(peak);
  for(let i=0;i<lo;i++) assert(D[i]<=D[i+1]);
  for(let i=lo;i<=hi;i++) assert(D[i]===peak);
  for(let i=hi;i<n;i++) assert(D[i]>=D[i+1]);
  return [lo,hi];
}
function check(e,t,mark,lengths,pend) {
  const n=1+lengths.reduce((s,x)=>s+x,0)+pend.reduce((s,[a,b,c])=>s+a+2*b+3*c,0);
  const s=roots(e,t,mark,lengths,pend);
  let [lo,hi]=[0,n];
  for(let l=0;l<=3;l++) {
    const [A,B]=finish(l?fold(s,paths[l]):s);
    const [a,b]=modes(add(A,B),n+l);
    lo=Math.max(a,lo);hi=Math.min(b,hi+(l?1:0));assert(lo<=hi);
  }
}
const counts=[];
for(let n=1;n<=5;n++) {
  const sk=skeletons(n); assert.equal(sk.length,[0,1,2,4,4,2][n]);
  for(const {e,t} of sk) {
    let ct=0;
    for(let u=0;u<n;u++) {
      if(!t[u]) continue;
      const residual=t.map((x,i)=>x-+(i===u));
      const pend=[];
      function visit(v,lengths) {
        if(v===n) { check(e,t,u,lengths,pend); ct++; return; }
        for(const p of compositions(residual[v],3)) {pend[v]=p;visit(v+1,lengths);}
      }
      for(const x of seq(3,e.length)) visit(0,x.map(y=>y+1));
    }
    counts.push(ct);
  }
}
const total=counts.reduce((a,b)=>a+b,0);
assert.equal(total,378364);
console.log("PASS",counts,total,"marked assignments");
