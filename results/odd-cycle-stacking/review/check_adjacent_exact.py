"""Exact integer outer-elimination proof for the published adjacent-stack SMT inputs."""
from itertools import product
from functools import cache
from math import gcd
import re
import argparse
from pathlib import Path
import sys
import types

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sources", type=Path, help="path to archived math_research directory")
parser.add_argument("--case", choices=("M","one-low","one-half","one-full","two-low","two-half","two-large"))
parser.add_argument("--bonus-only", action="store_true")
args = parser.parse_args()
sys.path.insert(0, str(args.sources.resolve()))
smt_adapter = types.ModuleType("smtcheck")
sys.modules["smtcheck"] = smt_adapter

def forbidden(*args):
    raise AssertionError("should only generate formulas, not call an SMT solver")
smt_adapter.query = forbidden

from adjacent_check import instance
from improve_slack import more
V='huvpq'
def parse(src):
 stack=[[]]
 for t in re.findall(r'[^()\s]+|[()]',src):
  if t=='(':stack.append([])
  elif t==')':x=tuple(stack.pop());stack[-1].append(x)
  else:stack[-1].append(t)
 return [x[1] for x in stack[0] if x[0]=='assert']
def add(x,y,t=1):return tuple(a+t*b for a,b in zip(x,y))
def scl(x,t):return tuple(t*a for a in x)
def chk(terms,R,side):
 def aff(q):
  if isinstance(q,str):
   if q not in V or len(q)!=1:return (int(q),0,0,0,0,0)
   i=V.index(q);return (R[i],*(3*(j==i) for j in range(5)))
  op,*a=q
  if op=='ite':
   assert a[0]==('<=','p','q')
   return aff(a[1 if side else 2])
  if op=='mod':
   x=aff(a[0]);m=int(a[1]);assert all(y%m==0 for y in x[1:])
   return (x[0]%m,0,0,0,0,0)
  if op=='*':return scl(aff(a[1]),int(a[0]))
  if op=='+':
   x=aff(a[0])
   for z in a[1:]:x=add(x,aff(z))
   return x
  if op=='-':
   x=aff(a[0])
   if len(a)==1:return scl(x,-1)
   for z in a[1:]:x=add(x,aff(z),-1)
   return x
  raise ValueError(q)
 def dnf(e,want=True):
  op,*args=e
  if op=='not':return dnf(args[0],not want)
  if op in ('and','or'):
   q=[dnf(x,want) for x in args]
   if (op=='and')==want:return [sum(z,[]) for z in product(*q)]
   return sum(q,[])
  x,y=map(aff,args);D=add(x,y,-1)
  a,b=D[1:],-D[0]
  nx=tuple(-v for v in a)
  if op=='<=':return [[(a,b)]] if want else [[(nx,-b-1)]]
  if op=='<':return [[(a,b-1)]] if want else [[(nx,-b)]]
  if op=='>=':return [[(nx,-b)]] if want else [[(a,b-1)]]
  if op=='>':return [[(nx,-b-1)]] if want else [[(a,b)]]
  if op=='=':return [[(a,b),(nx,-b)]] if want else [[(a,b-1)],[(nx,-b-1)]]
  raise ValueError(e)
 d={}
 def addrow(A,b,D):
  g=gcd(*A)
  if not g:return b>=0
  A=tuple(v//g for v in A);b//=g
  D[A]=min(D.get(A,b),b)
  return True
 for i in range(5):addrow(tuple(-(i==j) for j in range(5)),0,d)
 for x,b in dnf(('<=','p','q'),side)[0]:addrow(x,b,d)
 choices=[]
 for e in terms:
  q=[]
  for alt in dnf(e):
   dd={}
   if all(addrow(x,b,dd) for x,b in alt):q.append(dd)
  if not q:return 0
  if any(not conjunction for conjunction in q):continue
  if len(q)==1:
   for A,b in q[0].items():addrow(A,b,d)
  else:choices.append(q)
 @cache
 def eliminate(rows):
  d=dict(rows);n=len(rows[0][0]) if rows else 0
  while n and d:
   eq=next(((A,b) for A,b in d.items() if d.get(scl(A,-1))==-b),None)
   if eq:
    A,b=eq;j=max(range(n),key=lambda i:abs(A[i]))
    if A[j]<0:A,b=scl(A,-1),-b
    k=A[j];new={}
    for C,e in d.items():
     F=add(scl(C,k),A,-C[j]);f=k*e-C[j]*b
     if not addrow(F[:j]+F[j+1:],f,new):return True
    d=new;n-=1;continue
   j=min(range(n),key=lambda j:sum(A[j]>0 for A in d)*sum(A[j]<0 for A in d))
   pos,neg,zero=[],[],{}
   for A,b in d.items():
    c=A[j];a=A[:j]+A[j+1:]
    if c>0:pos.append((a,b,c))
    elif c<0:neg.append((a,b,-c))
    else:
     if not addrow(a,b,zero):return True
   for A,b,p in pos:
    for C,e,q in neg:
     E=tuple(u*q+v*p for u,v in zip(A,C));f=b*q+e*p
     if not addrow(E,f,zero):return True
   d=zero;n-=1
  return False
 for branch in product(*choices):
  D=d.copy()
  for x in branch:
   for A,b in x.items():addrow(A,b,D)
  if not eliminate(tuple(sorted(D.items()))):return tuple(sorted(D.items()))
 return 0
for which in ((1,) if args.bonus_only else (0,1)):
 for c in ('M','one-low','one-half','one-full','two-low','two-half','two-large'):
  if args.case and c!=args.case:continue
  T=parse(more(c,3) if which else instance(c))
  u=(0,) if c=="M" or c.startswith("one-") else range(3)
  v=(0,) if c=="M" else range(3)
  for R in product(range(3),u,v,range(3),range(3)):
   if R[0]==0:continue
   for side in (0,1):
    left=chk(T,R,side)
    if left:
     print(c,which,R,side,left);raise SystemExit(1)
  print('verified',c,'one-third' if which else 'ordinary',flush=True)
