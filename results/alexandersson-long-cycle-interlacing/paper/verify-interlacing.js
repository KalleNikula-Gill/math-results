#!/usr/bin/env node
"use strict";
/* Computational appendix to Interlacing for permutations with a minimum cycle length.
   Run with Node.js (ES2022 or later). No dependencies and no network access.
   node verify-interlacing.js [all | bounds | angles | tails | roots | cycles]
   Each section is independent. The paper defines f, g, u, norm and the error bounds.
   Variable suffixes Lo and Hi denote lower and upper bounds, respectively.
*/
// Angular error majorants and outward bounds for elementary operations.
const PIM=3.14,PIP=22/7,ERR=(1/281474976710656);
function square(x) { return x*x; }
function cube(x) { return x*x*x; }
function up(x) {
  return x+Math.abs(x)*ERR+1e-280
}
function dn(x) {
  return x-Math.abs(x)*ERR-1e-280
}
function su(x) {
  if(!x)return 0;
  const y=Math.sqrt(x);
  return up(.5*up(y+up(x/y)))
}
function sqrtLo(x) {
  return dn(x/su(x))
}
function eu(x) {
  if(x<0)return up(1/el(-x));
  if(x>128)return Infinity;
  let q=x/128,t=1,s=1;
  for(let i=1;i<=20;i++) {
    t=up(up(t*q)/i);
    s=up(s+t)
  }
  s=up(s+up(t/10));
  for(let i=0;i<7;i++)s=up(s*s);
  return s
}
function el(x) {
  if(x>128)return 1e52;
  let q=x/128,t=1,s=1;
  for(let i=1;i<=20;i++) {
    t=dn(dn(t*q)/i);
    s=dn(s+t)
  }
  for(let i=0;i<7;i++)s=dn(s*s);
  return s
}
function pu(x,m) {
  let v=1;
  while(m>0) {
    if(m%2)v=up(v*x);
    m=Math.floor(m/2);
    if(m)x=up(x*x)
  }
  return v
}
function belowmass(j,k) {
  let l=(j-1)/4,u=j/4;
  if(j<=8)return up(up(1/dn(Math.max(1,l-1/k)))-dn(1/u))+(j===8?up(.26/k):0);
  return 0
}
// Upper bin masses for successive differences of restricted-cycle probabilities.
function shift(K,finite) {
  let B=4,mmax=56, f=Array(mmax+1).fill(0);
  f[4]=1;
  let top=up(.57+.5/K),osc=up(top-.5);
  if(finite) {
    let lo=[1],hi=[1];
    // start b_m=k a_m= k for m=0; interval propagation by convex recurrence
    lo[0]=hi[0]=K;
    for(let m=1;m<=14*K;m++) {
      if(m<K)lo[m]=hi[m]=0;
      else {
        lo[m]=Math.max(0,dn(dn(dn((m-1)*(lo[m-1]||0))+lo[m-K])/m));
        hi[m]=up(up(up((m-1)*(hi[m-1]||0))+hi[m-K])/m)
      }
      if(m>K) {
        let delta=up(Math.max(up(hi[m-K]-lo[m-1]),up(hi[m-1]-lo[m-K]))/m);
        let j=Math.ceil(4*m/K);
        f[j]=up(f[j]+delta)
      }
    }
    top=up(Math.max(...hi.slice(2*K-1,3*K)));
    osc=up(top-.5);
  }
  else {
    for(let j=5;j<=8;j++)f[j]=up(belowmass(j,K));
    for(let j=9;j<=mmax;j++) {
      let lo=(j-1)/4,hi=j/4,a=up(up(.25+up(1/K))/lo),t=0;
      for(let v=j-4;v<j;v++)t=up(t+f[v]);
      let d=lo<3?Math.max(up(up(1/(lo-1))-.5),up(top-dn(1/(hi-1)))):osc;
      f[j]=Math.min(up(up(a/dn(1-a))*t),up(a*d))
    }
  }
  let H=26,C=[null,f],tail=1;
  for(let j=2;j<=14;j++)tail=up(tail/j);
  for(let h=2;h<=H;h++) {
    let a=C[h-1],b=Array(a.length+f.length-1).fill(0);
    for(let i=4*(h-1);i<a.length;i++)for(let j=4;j<f.length;j++)b[i+j]+=a[i]*f[j];
    // positive dot product length ≤57, inflate once
    C[h]=b.map(v=>up(v*(1+1e-13)+1e-275));
  }
  return {
    f,C,top,osc,tail,H
  }
}
// Majorants for |w_r|^(k-1), including the whole omitted pole tail.
function kernel(K,A,rEnd=99) {
  let arr=[];
  for(let i=1;i<=rEnd;i+=2) {
    let ku=up(K*A),base=up(1/dn(1+dn((i*i-1)/ku)));
    let g=pu(base,Math.floor((K-1)/2));
    if(K%2===0)g=up(g*su(base));
    arr.push( {
      i,g,u:0
    })
  }
  // tail of g at r>rEnd, logarithmic slope >=8 in |r|
  let slope=dn((K-1)*rEnd*rEnd/up(K*A+rEnd*rEnd-1));
  if(slope<6)throw Error('slope '+slope);
  let tail=up(arr.at(-1).g*rEnd*rEnd/dn(slope-2));
  // both signs weighted tail
  return {
    arr,tail
  }
}
// Memoize powers of b^(1/8) on the degree-ratio grid.
function prepow(b) {
  let a=su(su(su(b))),d=[1];
  return (m)=> {
    while(d.length<=m)d.push(up(d.at(-1)*a));
    return d[m]
  }
}
// Singleton and multiple-pole error sums on one degree-ratio band.
function analysisBand(K,finite,L0,L1,c,S,opt= {
}) {
  const b=Math.min(su(up((up(c*c*L1/(PIM*PIM))+up(1/K))/K)),su(up(4/(PIM*PIM)+up(1/(K*K)))));
  const A0=up(up(c*c*L1/(PIM*PIM))+up(1/K)),A=finite?Math.min(A0,up(up(4*K/(PIM*PIM))+up(1/K))):A0;
  const ker=kernel(K,A,opt.rEnd||99),arr=ker.arr,tail=ker.tail;
  let T0=tail,T1=tail;
  for(let y of arr) {
    T0=up(T0+up(2*y.g));
    T1=up(T1+up(2*y.i*y.g))
  }
  for(let x of arr) {
    let s=up(tail/2);
    for(let y of arr)s=up(s+up(y.g*up(up(1/(x.i+y.i))+(x.i===y.i?0:up(1/Math.abs(x.i-y.i))))));
    x.u=up(b*s);
    x.pp=prepow(x.g)
  }
  let umax=up(b*up(.75+up((T0-2)/2)));
  // all i incl tails; refine by explicitly summing small i
  let utail=up(b*up(up(2/(arr.at(-1).i-1))+up((T0-2)/2)));
  umax=Math.max(utail,...arr.map(y=>y.u));
  let norm=up(.907*eu(up(2*arr[0].u))),sig=up(b/L0);
  let pureW=tail,pureV=tail;
  for(let x of arr.slice(1)) {
    let xp=x.pp(Math.round(8*L0));
    pureW=up(pureW+up(2*x.i*xp));
    pureV=up(pureV+up(2*xp))
  }
  let coeff=arr.map(y=>1),coeffTail=1,near=0,farW=0,farV=0,method="split",hmax=Math.floor(L1+1/K);
  let nearS=up(2*norm*up(S.tail+S.f.reduce((s,v,i)=>i/4>L0?up(s+v):s,0)));
  let delta=up(norm*(L0<3?.5:S.osc)*sig*up(2+pureW));
  let last=Math.min(S.H,Math.max(hmax,12));
  // exact outstanding h>=last+1 bounded both near+far
  for(let h=2;h<=last;h++) {
    let conv=S.C[h],ld=Math.round(L0*8), cut=Math.floor(ld/2);
    let smallTail=up(h*(1<<(h-1))*S.tail);
    let highMass=up(conv.slice(cut+1).reduce((s,v)=>s+v,0)*(1+5e-13)+smallTail);
    for(let ix=0;ix<arr.length;ix++)coeff[ix]=up(up(coeff[ix]*arr[ix].u)/(h-1));
    coeffTail=up(up(coeffTail*utail)/(h-1));
    near=up(near+up(2*norm*coeff[0]*highMass));
    if(h<=hmax) {
      for(let ix=1;ix<arr.length;ix++) {
        let x=arr[ix];
        let rem=0;
        for(let y=4*h;y<=cut;y++)rem+=(conv[y]||0)*x.pp(ld-2*y);
        rem=up(up(rem*(1+1e-12))+highMass);
        let term=up(2*norm*x.g*coeff[ix]*rem);
        farW=up(farW+up(x.i*term));
        farV=up(farV+term)
      }
      let extra=up(norm*tail*coeffTail*(1<<h));
      farW=up(farW+extra);
      farV=up(farV+extra)
    }
  }
  let rest=0,mh=up(2*umax),tt=1;
  for(let j=1;j<=last;j++)tt=up(up(tt*mh)/j);
  if(mh<last+1)rest=up(up(2*norm*T1*tt)/dn(1-up(mh/(last+1))));
  else rest=Infinity;
  let aw=up(near+farW+nearS+up(norm*S.top*pureW)+delta+rest),av=up(near+farV+nearS+up(norm*S.top*pureV)+rest);
  // Secondary option: full residues at all poles with |w_r|>=exp(-eta/k).
  // approximate far-pole amplitude by vertical-derivative bound (separate term, next).
  let nmin=K*L0,R2=up(c*c*K*L1+PIP*PIP);
  let phaseT=0;
  if(A===A0)phaseT=T0;
  else {
    let d=kernel(K,A0,199);
    phaseT=up(d.tail+up(2*d.arr.reduce((s,x)=>s+x.g,0)*(1+1e-12)))
  }
  let Jbar=up(1/c+up(1/sqrtLo(nmin))*(1+1e-12));
  let xend=up(PIP*Jbar/sqrtLo(nmin)+(1+1/nmin)*cube(PIP*Jbar)/(3*sqrtLo(nmin))+PIP*(Jbar/sqrtLo(nmin)+.4/sqrtLo(K-1))*eu(up(square(PIP)*square(Jbar)/(2*L0))));
  xend=up(xend*(1+1e-12));
  return {
    aw,av,score:up(aw*aw+av*av),phase:up(phaseT/L0),end:dn(1-up(xend*xend/2)),norm,umax,T1,utail,b,tail,near,farW,delta,rest
  }
}
// Exponentially tilted bounds for the pole expansion.
function vtilt(S,eta) {
  let v=up(S.f.reduce((a,z,j)=>a+z*eu(up(eta*j/4)),0)*(1+1e-12));
  let term=up(S.tail*eu(up(15*eta)));
  return up(v+up(term/dn(1-up(eu(eta)/15))))
}
function tiltBand(K,finite,L0,L1,c,S,eta,Y) {
  let y=Y||analysisBand(K,finite,L0,L1,c,S), v=vtilt(S,eta),partial=up(y.norm*y.T1*v*eu(up(up(v*y.umax)-eta*L0))*(1+1e-12));
  let n0=K*L0,Amax=up(c*c*L1/(PIM*PIM)+1/K);
  let hcoef=up(K*(eu(up(2*eta/K))-1)), dr=dn(8/hcoef-1/K);
  // s^2 >=pi^2*k*dr if a farther pole included.
  let vert= up(PIP*(1/(PIM*sqrtLo(dn(K*dr)))+.4/sqrtLo(K-1))*eu(up(eta+1/(2*dr)))*(1+1e-12));
  let logcoef=dn(1-.5*(eu(up(2*eta/K))-1)), decay=dn(.5*square(PIM)*logcoef/(c*c+square(PIP)/n0));
  let polar=0,scalar=0;
  for(let r=3;r<=25;r+=2) {
    if(finite&&((r*r-1)>up((K*hcoef)*Math.min(Amax,4*K/(PIM*PIM)+1/K)/K)))continue;
    let f=eu(up(up(vert*(r-1))-dn(decay*(r*r-1))));
    polar=up(polar+up(r*f));
    scalar=up(scalar+f)
  }
  if(!finite)polar=up(polar+1e-20),scalar=up(scalar+1e-20);
  // r>=27, verify by geometric ratio for decay>=.4 and vert<2
  let boundary=up(y.norm*y.T1*y.b/(L0*Math.max(1,Math.floor(L0)-1))*(1+1e-12));
  // replace with factorial
  for(let j=2;j<Math.floor(L0)-1;j++)boundary=up(boundary/j);
  let aw=up(partial+polar+boundary),av=up(partial+scalar);
  return {
    aw,av,score:up(aw*aw+av*av),phase:y.phase,end:y.end,partial,polar,v,vert,decay,eta
  }
}
// Direct contour estimates for k=3,...,10.
function smallContour() {
  let C=[[1],[0,1]];
  for(let j=2;j<=10;j++) {
    let old=C[j-1],a=Array(old.length+1).fill(0);
    for(let i=0;i<old.length;i++) {
      a[i]+=i*old[i];
      a[i+1]+=(j-1-i)*old[i]
    }
    C[j]=a
  }
  let worst=[0,0,0],arg=[];
  for(let k=3;k<=10;k++)for(let l=0;l<200*k;l++) {
    let sl=l/100,sh=(l+1)/100,xlo=dn(1/eu(sh)),xhi=up(1/el(sl)),R2=up(sh*sh+PIP*PIP),rad=up(1.2*su(R2)),p=1,w=1,M=0;
    for(let j=1;j<k;j++) {
      p=up(p*rad/j);
      w=up(w/dn(1+xlo));
      let hlo=0,hhi=0;
      for(let d=C[j].length-1;d>=0;d--) {
        let z=[hlo*xlo,hlo*xhi,hhi*xlo,hhi*xhi];
        hlo=dn(C[j][d]-up(Math.max(...z)));
        hhi=up(C[j][d]-dn(Math.min(...z)))
      }
      M=up(M+up(p*w*Math.max(-hlo,hhi)))
    }
    let contour=up(11*R2/PIM*eu(2*M)*pu(up(10/11),256)*(1+1e-12)),far=0;
    if(8*square(PIM)<=.44000000001*R2) {
      let d=up(1/dn(1+dn(8*square(PIM)/R2)));
      far=up(3*pu(d,128)*eu(2*M)*(1+1e-12))
    }
    let val=[contour,far,M];
    val.forEach((z,i)=> {
      check(Number.isFinite(z), "non-finite contour bound");
      if(z>worst[i])worst[i]=z,arg[i]=[k,sl]
    })
  }
  return {
    worst,arg
  }
}
// Positive occupancy probabilities. Each component of a row is enclosed separately.
// The additive subnormal pad is small enough for binomial probabilities near 10^-308.
function positiveUpper(x) {
  return x === 0 ? 0 : x + x * (1/281474976710656) + 6e-323;
}
function positiveLower(x) {
  return x === 0 ? 0 : Math.max(0, x - x * (1/281474976710656) - 6e-323);
}
function ceilRootRatio(n, numerator, denominator) {
  let j = Math.ceil(Math.sqrt(n) * denominator / numerator);
  while (j*j*numerator*numerator < n*denominator*denominator) ++j;
  while ((j-1)*(j-1)*numerator*numerator >= n*denominator*denominator) --j;
  return j;
}
function occupancyCertificate(k, coverage) {
  const N = 64*k, uMax = 2*ceilRootRatio(N,12,5), M=k+1;
  const blank = () => new Float64Array(uMax+1);
  const rowLo = Array.from( {
    length:M
  },blank), rowHi = Array.from( {
    length:M
  },blank);
  rowLo[0][0]=rowHi[0][0]=1;
  const binLo=[], binHi=[], incrementHi=blank();
  for(let u=1;u<=uMax;u++) {
    binLo[u]=new Float64Array(u+1);
    binHi[u]=new Float64Array(u+1);
    for(let b=1;b<=u;b++) {
      let lo=1,hi=1;
      for(let j=0;j<k-1;j++) {
        lo=positiveLower(lo*(b/u));
        hi=positiveUpper(hi*(b/u));
      }
      binLo[u][b]=lo;
      binHi[u][b]=hi;
    }
  }
  let maxScore=0,maxGap=0,maxEnd=0,maxB=0,maxDm=0,maxDa=0;
  for(let n=k-1;n<=N;n++) {
    const prev=(n+1-k)%M, cur=n%M, next=(n+1)%M;
    rowLo[next][0]=rowHi[next][0]=0;
    for(let u=1;u<=uMax;u++) {
      let lo=0,hi=0;
      const den=u*(n+2-k), blo=binLo[u],bhi=binHi[u];
      for(let b=1;b<=u;b++) {
        lo+=blo[b]*rowLo[prev][u-b];
        hi+=bhi[b]*rowHi[prev][u-b];
        const rat=(u-b)*(n+1)/den;
        blo[b]=positiveLower(blo[b]*rat);
        // A zero caused by subnormal underflow is less than Number.MIN_VALUE.
        bhi[b]=rat === 0 ? 0 : positiveUpper(bhi[b]*rat)+1e-323;
      }
      // Every dot product has at most 86 terms. Inflate for all rounded products/sums.
      lo=Math.max(0,lo*(1-1e-13)-1e-320);
      hi=hi*(1+1e-13)+1e-320;
      incrementHi[u]=hi;
      rowLo[next][u]=positiveLower(rowLo[cur][u]+lo/u);
      rowHi[next][u]=Math.min(1,positiveUpper(rowHi[cur][u]+hi/u));
    }
    if(n<Math.max(256,2*k-1)) continue;
    coverage.rows++;
    const J=ceilRootRatio(n,12,5),lo=rowLo[cur],hi=rowHi[cur];
    let gap=0,coreGap=0,centralD=0,outerD=0;
    for(let u=1;u<2*J-1;u++) {
      const G=up(pu(up(1-dn(1/((u+1)*(u+1)))),n)*hi[u]*hi[u+2]/(square(lo[u+1]))*(1+1e-12));
      gap=Math.max(gap,G);
      if(u<J)coreGap=Math.max(coreGap,G);
    }
    for(let u=1;u<=2*J;u++) {
      const d=up(incrementHi[u]/lo[u]);
      outerD=Math.max(outerD,d);
      if(u<=J)centralD=Math.max(centralD,d);
    }
    const end=up(eu(up(-n/(2*J*J)))*hi[J-1]/lo[J]*(1+1e-12));
    const b=up(1.492*coreGap), B=up(b/dn(1-b)), far=0.0001;
    const t=up((1+B+far)/dn(1-B)*(1+1e-12));
    const score=up((B+(1+t)*b/square(1-b)+t*centralD+outerD*(1+t)*B+far)*(1+1e-12));
    maxScore=Math.max(maxScore,score);
    maxGap=Math.max(maxGap,gap);
    maxEnd=Math.max(maxEnd,end);
    maxB=Math.max(maxB,b);
    maxDm=Math.max(maxDm,centralD);
    maxDa=Math.max(maxDa,outerD);
  }
  return [maxScore,maxGap,maxEnd,maxB,maxDm,maxDa];
}
// Exact integer insertion, root isolation and cycle-refinement Sturm check.
function addpol(a,b) {
  const c=Array(Math.max(a.length,b.length)).fill(0n);
  for(let i=0;i<c.length;i++)c[i]=(a[i]||0n)+(b[i]||0n);
  return c
}
function mulpol(a,b,w) {
  if(!a.length||!b.length)return [];
  let c=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return c.map(v=>v*w)
}
function bin(n,j) {
  let a=1n;
  for(let i=1;i<=j;i++)a=a*BigInt(n-i+1)/BigInt(i);
  return a
}
function ins(n,p) {
  if(!p.length)return [];
  let c=Array(p.length+1).fill(0n);
  for(let i=0;i<p.length;i++) {
    c[i]+=BigInt(i)*p[i];
    c[i+1]+=BigInt(n-i)*p[i]
  }
  while(c.length&&c[c.length-1]===0n)c.pop();
  return c
}
const bit=270n,D=1n<<bit,S=1n<<45n;
// Optional proof hints for the independent Lean checker. One byte records
// eight bisection choices. The Lean checker recomputes both endpoint signs.
let witnessBytes;
function roots(c,old,n) {
  if(c[0]!==1n || c[c.length-1]!==1n || c.length!==n-1)throw Error("degree "+n);
  const p=c.map(x=>x*S), d=p.length-1, err=BigInt(d), sign=(a)=> {
    if(!a)return 1;
    let v=p[d];
    for(let i=d-1;i>=0;i--)v=p[i]-(a*v>>bit);
    if(v>err)return 1;
    if(v< -err)return -1;
    let w=c[d];
    for(let i=d-1;i>=0;i--)w=(c[i]<<BigInt(d-i)*bit)-a*w;
    return w>0n?1:w<0n?-1:0;
  };
  const sites=n%2===0?[[D,D],...old, [0n,0n]]:[...old,[0n,0n]];
  let brackets=[];
  for(let j=1;j<sites.length;j++) {
    let hi=sites[j-1][1], lo=sites[j][0];
    if(lo>=hi)throw Error("touch "+n);
    let slo=sign(lo),shi=sign(hi);
    if(slo*shi!==-1)throw Error("sign "+n+","+j);
    let choices=0;
    for(let b=0;b<8;b++) {
      let mid=(hi+lo)>>1n;
      if(mid===hi||mid===lo)break;
      let sm=sign(mid);
      if(sm===0) {
        if(witnessBytes) throw Error("unexpected interior dyadic zero");
        lo=hi=mid;
        break
      }
      if(sm===slo){lo=mid;choices|=1<<(7-b);}
      else hi=mid;
    }
    if(witnessBytes) witnessBytes.push(choices);
    brackets.push([hi,lo]);
  }
  if(brackets.length!==Math.floor((n-2)/2))throw Error("count "+n);
  return brackets
}
function setup(N) {
  let C=[[],[0n,1n]], B=[[],[],[]];
  for(let m=2;m<=N;m++) {
    C[m]=ins(m-1,C[m-1]);
    if(m>=3)B[m]=roots(C[m].slice(1),B[m-1],m)
  }
  return {
    C,B
  }
}
function run(C,B,k,N) {
  let n0=2*k,br=B[n0-1],E=[[1n]];
  for(let m=1;m<n0;m++)E[m]=m<k?[]:C[m];
  let cnt=0;
  for(let m=n0;m<=N;m++) {
    E[m]=addpol(ins(m-1,E[m-1]),mulpol(C[k],E[m-k],bin(m-1,k-1)));
    br=roots(E[m].slice(1),br,m);
    cnt+=br.length;
  }
  return cnt
}
function tr(a) {
  while(a.length&&a[a.length-1]===0n)a.pop();
  return a
}
function gcd(x,y) {
  x=x<0n?-x:x;
  y=y<0n?-y:y;
  while(y) {
    let v=x%y;
    x=y;
    y=v
  }
  return x
}
function prim(p) {
  tr(p);
  if(!p.length)return p;
  let g=p.reduce(gcd);
  return p.map(v=>v/(g<0n?-g:g))
}
function remp(p,q) {
  p=p.slice();
  let lead=q[q.length-1],m=lead<0n?-lead:lead,s=lead<0n?-1n:1n;
  while(p.length>=q.length) {
    let off=p.length-q.length,l=p.at(-1)*s;
    p=p.map(x=>m*x);
    for(let j=0;j<q.length;j++)p[j+off]-=l*q[j];
    p=prim(p)
  }
  return p
}
function rootcount(p) {
  let q=prim(p.slice(1).map((a,i)=>a*BigInt(i+1))),s=[prim(p.slice()),q];
  while(s.at(-1).length>1) {
    let h=prim(remp(s.at(-2),s.at(-1)).map(v=>-v));
    if(!h.length)break;
    s.push(h)
  }
  let order=s.map(p=>p.length-1),sgn=s.map(p=>p.at(-1)>0n?1:-1);
  let variations=x=>x.slice(1).filter((v,j)=>v!=x[j]).length;
  return {
    r:variations(sgn.map((a,j)=>a*(order[j]%2?-1:1)))-variations(sgn),order,sgn
  }
}
function check(condition, label) {
  if (!condition) throw new Error(label);
}
function takeMaximum(row, entries) {
  for(let j=0;j<entries.length;j++) {
    check(Number.isFinite(entries[j]), "non-finite entry in a certificate table");
    row[j] = Math.max(row[j] ?? 0, entries[j]);
  }
}
function angleTable(K, finite, coverage) {
  const S=shift(K,finite), c=finite?2.4:2.8, result=[];
  for(let a=finite?1.875:2; a<64; ) {
    const b=a+(a<20?.125:1);
    if(!finite || b*K>=Math.max(2*K-1,256)) {
      coverage.bands++;
      check(K*a>=230, "lower endpoint for the global endpoint bound");
      const direct=analysisBand(K,finite,a,b,c,S);
      let candidates=[direct];
      if((finite && a>=8)||a>=20) {
        for(const eta of (finite?[.5,.75,1]:[1])) {
          const alt=tiltBand(K,finite,a,b,c,S,eta,direct);
          if(!finite)check(alt.vert<2 && alt.decay>.4,"omitted vertical tail");
          candidates.push(alt);
        }
      }
      const chosen=candidates.sort((p,q)=>p.score-q.score)[0];
      const radial=su(up(c*c*b/(K*PIM*PIM)+1/(K*K))*(1+1e-12));
      const phase=up(direct.phase*Math.min(1,radial));
      check(chosen.end>.3,"endpoint");
      takeMaximum(result,[chosen.score,phase,up(chosen.av/chosen.end),chosen.aw]);
    }
    a=b;
  }
  return result;
}
function smallDegrees() {
  const {
    C,B
  }
  =setup(256);
  let count=0;
  for(let k=3;k<=128;k++) count+=run(C,B,k,256);
  return count;
}
// Scalar estimates in the analytic regimes. The factors 1+/-1e-12 enclose
// the short positive products here. Subtractions of exponential terms use
// separate upper and lower enclosures for their operands.
function analyticConstants() {
  function upper(x) { return up(x*(1+1e-12)); }
  function lower(x) { return dn(x*(1-1e-12)); }
  function extraPoles(B,D) {
    // For r>=27, B<=2 and D>=.4 bound the whole weighted tail by 1e-20.
    let weighted=1e-20, ordinary=1e-20;
    for(let r=3;r<=25;r+=2) {
      const term=eu(up(up(B*(r-1))-dn(D*(r*r-1))));
      weighted=up(weighted+r*term);
      ordinary=up(ordinary+term);
    }
    return [ordinary,weighted];
  }
  const tiltMass=up(eu(.5)*eu(eu(.5))-.5*el(1))*(1+1e-12);
  check(tiltMass<7.5,"variation under tilt");
  const p=up(9.5*.645), t=up(2+.8*8);
  let sixteenth=t;
  for(let j=0;j<4;j++)sixteenth=su(sixteenth);
  // p < 6+3/16 and t > 1. The envelope decreases for L>=64.
  const truncation=upper(.907*7.5*2.7*64*eu(up(p-32))*pu(t,6)*pu(sixteenth,3));
  check(truncation<.004,"uniform truncation error");
  const angularGap=dn(8/up(11*(eu(up(1/11))-1))-1/11);
  check(angularGap>7.18,"retained pair cutoff");
  const vertical=upper(PIP*(1/(PIM*sqrtLo(7.18*11))+.4/sqrtLo(10))*eu(up(.5+1/(2*7.18))));
  const decay=lower(.5*square(PIM)*.95/(9+square(PIP)/704));
  check(vertical<.92 && decay>.51,"retained pair amplitude and decay");
  const retained=extraPoles(.92,.51);
  check(retained[1]<.325,"retained secondary poles");
  const contour=upper(11*(9*256+square(PIP))/PIM*eu(1.2)*pu(up(10/11),256));
  const outside=extraPoles(0,.44).map(x=>upper(x*eu(1.2)+contour));
  check(outside[0]<.11 && outside[1]<.31,"outer contour bounds");
  for(let k=3;k<=10;k++) {
    const a=eu(up(-2*k+.5*su(up(4*k*k+PIP*PIP))));
    check(upper(pu(up(2.4),k-1)*a/dn(1-a))<.6,"small k outer analytic factor");
  }
  const sets=[[.033,.25,.37],[.089,.394,.695],[.108,.193,.25],[.004,.45,.45]];
  const tail=sets.map(([b,d0,d1])=>{
    const B=upper(b/(1-b)), T=upper((1+B+.0001)/(1-B));
    return upper(B+(1+T)*b/square(1-b)+T*d0+(1+T)*B*d1+.0001);
  });
  check(tail.every(x=>x<.97),"uniform occupancy signs");
  console.log("analytic bounds",{tiltMass,truncation,retained,outside,tail});
}
function runCertificate() {
  const part=typeof process==="undefined"?"all":(process.argv[2]||"all");
  if(part === "witnesses") {
    if(process.argv.length !== 4) throw Error("supply a witness output path");
    witnessBytes=[];
    const count=smallDegrees();
    check(count === 1349502,"isolated-root count");
    require("node:fs").writeFileSync(process.argv[3],Buffer.from(witnessBytes).toString("hex")+"\n",{flag:"wx"});
    console.log("restricted roots",count,"bytes including single-cycle seeds",witnessBytes.length);
    return;
  }
  check(["all","bounds","angles","tails","roots","cycles"].includes(part),"unknown certificate section");
  if(["all","bounds"].includes(part)) analyticConstants();
  if(["all","angles"].includes(part)) {
    const small=smallContour();
    check(small.worst[0]<.033 && small.worst[1]<1e-8,"small contour");
    const finite=[], fixedCoverage={bands:0}, uniformCoverage={bands:0};
    for(let k=11;k<=160;k++)takeMaximum(finite,angleTable(k,true,fixedCoverage));
    const uniform=angleTable(161,false,uniformCoverage);
    check(fixedCoverage.bands===25084 && uniformCoverage.bands===188, "degree-ratio band count");
    check(finite[0]<.749 && finite[1]<.250 && finite[2]<.673,"finite angles");
    check(uniform[0]<.913 && uniform[1]<.114 && uniform[2]<.626,"uniform angles");
    const A=up(square(2.8)*2/(square(PIM))+1/161),ker=kernel(161,A);
    let T=ker.tail,V=ker.tail,W=ker.tail;
    for(const x of ker.arr) {
      T=up(T+2*x.g);
      if(x.i!==1) {
        V=up(V+x.g);
        W=up(W+x.i*x.g)
      }
    }
    W=up(W+su(up(A/161))*T*T/2*(1+1e-12));
    check(V<.088 && W<.50,"first transition");
    console.log("angular tables", {
      small:small.worst,finite,uniform,boundary:[V,W],bands:[fixedCoverage.bands,uniformCoverage.bands]
    });
  }
  if(["all","tails"].includes(part)) {
    const result=[], coverage={rows:0};
    for(let k=11;k<=160;k++)takeMaximum(result,occupancyCertificate(k,coverage));
    check(coverage.rows===781526,"occupancy row count");
    check(result[0]<.18 && result[1]<.31 && result[2]<.17 && result[3]<.04,"occupancy");
    console.log("occupancy table",result,"rows",coverage.rows);
  }
  if(["all","roots"].includes(part)) {
    const count=smallDegrees();
    check(count===1349502,"isolated-root count");
    console.log("integer-isolated positive-coordinate roots",count);
  }
  if(["all","cycles"].includes(part)) {
    const c1=[77760,-1476144,558576,120216,2016,1].map(BigInt);
    const c2=[-76032,-1097712,435204,111276,1749].map(BigInt),y=10000n;
    const polynomial=c1.map((a,j)=>a+y*(c2[j]||0n)+(j===3?5775n*y*y:0n));
    const sturm=rootcount(polynomial);
    check(sturm.r===3,"fugacity Sturm sequence");
    console.log("cycle fugacity",sturm);
  }
}
runCertificate();

