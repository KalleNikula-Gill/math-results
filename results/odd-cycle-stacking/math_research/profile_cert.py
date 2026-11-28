"""Exact (rational SMT) universal size-S exclusions via deficit-height prices and centered interval certificates."""
from price_reduce import minimal
from smtcheck import query
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
import sys,time,hashlib
def lin(row):
 v=[]
 for i,a in enumerate(row):
  if a:v.append('x%d'%i if a==1 else f'(* {a} x{i})')
 return '0' if not v else v[0] if len(v)==1 else '(+ '+' '.join(v)+')'
def instance(n,h,p,lo,hi,edge=True):
 N=2*n+1;H=1<<(n-1);S=5*H-3;w=[1<<x for x in h];W=2*sum(w)-1
 lo=max(lo,(1<<n)//8+1);hi=min(hi,S-H) # p>=4H-2 already stackable
 if lo>hi or (w[p]-1)*lo+S>W:return None
 o=['(set-logic QF_LRA)']
 X=['x%d'%i for i in range(N)]
 for i,x in enumerate(X):
  o.extend([f'(declare-const {x} Real)',f'(assert (>= {x} 0))'])
 o+= [f'(assert (= (+ {" ".join(X)}) {S}))',f'(assert (<= {lin(w)} {W}))',f'(assert (>= {X[p]} {lo}))',f'(assert (<= {X[p]} {hi}))']+[f'(assert (<= {x} {X[p]}))'for x in X]
 if edge:
  for a in [(p-1)%N,(p+1)%N]:
   d=[min((x-p)%N,(p-x)%N,(x-a)%N,(a-x)%N)for x in range(N)];M=1<<max(d)
   # q/3 > loss-upper would stack after stabilization to the edge. Non-strict necessary relaxation.
   coeff=[-3*(M-(M>>v))for v in d];coeff[a]+=M
   o.append(f'(assert (<= {lin(coeff)} 0))')
 for l in range(1,n+2):
  for r in range(1,n+2):
   if l+r>=N-1:continue
   B=3*((1<<l)+(1<<r))-5
   if B+4>lo:continue
   ix=[(p+k)%N for k in range(-l,r+1)];ixset=set(ix);outside=[int(i not in ixset) for i in range(N)]
   wo=min(w[i]for i in range(N) if outside[i]);U=S-lo
   if wo>1:U=min(U,F(W-S-lo*(w[p]-1),wo-1))
   coef=[-5*z for z in outside];coef[p]-=1
   o.append(f'(assert (<= {lin(coef)} {5*B+20-S}))')
   if 2*lo>S+B or 4*(B+U+5)<lo-B:
    c=[-4*z for z in outside]
    for i,k in zip(ix,range(-l,r+1)):c[i]=abs(k)
    o.append(f'(assert (<= {lin(c)} {4*B+20}))')
 return '\n'.join(o)+'\n(check-sat)\n'
def check(n,info=False,res=1):
 H=1<<(n-1);S=5*H-3;N=2*n+1;start=time.monotonic();count=Counter();digest=hashlib.sha256()
 hh=sorted(minimal(n),key=lambda a:-sum(1<<j for j in a))
 for j,h in enumerate(hh):
  for p in sorted(range(N),key=lambda i:h[i]):
   todo=[(max(S//N,(1<<n)//8+1),S-H)]
   while todo:
    lo,hi=todo.pop();z=instance(n,h,p,lo,hi)
    if z is None:count['bound-only']+=1;continue
    out=query(z).strip();count[out]+=1;digest.update((z+out).encode())
    if out=='unsat':continue
    if out!='sat':raise RuntimeError(out)
    if hi-lo<res:
     print('STOP feasible relaxation',n,j,p,lo,hi,h,flush=True)
     print(query(z+'(get-value ('+' '.join('x%d'%i for i in range(N))+'))').strip(),flush=True);return False
    mid=(lo+hi)//2;todo.extend([(lo,mid),(mid+1,hi)])
  if info and j%10==9:print('passed',n,j,round(time.monotonic()-start,1),flush=True)
 print('PROVED',n,len(hh),dict(count),digest.hexdigest(),round(time.monotonic()-start,1),'s',flush=True);return True
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):check(n,True)
