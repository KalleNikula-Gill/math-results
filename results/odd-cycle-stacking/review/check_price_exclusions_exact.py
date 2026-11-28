"""Candidate dual multipliers via scipy; only exact integer certificates accept UNSAT."""
import re
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from functools import cache
import argparse
from pathlib import Path
import sys
import types

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sources", type=Path, help="path to archived math_research directory")
args = parser.parse_args()
sys.path.insert(0, str(args.sources.resolve()))
smt_adapter = types.ModuleType("smtcheck")
sys.modules["smtcheck"] = smt_adapter

@cache
def expr(tok):
 if isinstance(tok,str):
  if tok.startswith('x'): return (0,{int(tok[1:]):1})
  return (int(tok),{})
 op,*args=tok
 if op=='+':
  c=0;w={}
  for k in args:
   d,v=expr(k);c+=d
   for i,a in v.items():w[i]=w.get(i,0)+a
  return c,w
 if op=='*':
  c,v=expr(args[1]);t=int(args[0]);return t*c,{i:a*t for i,a in v.items()}
 if op=='-':
  c,v=expr(args[0]);return -c,{i:-a for i,a in v.items()}
 raise ValueError(tok)
def query(src):
 stack=[[]]
 for t in re.findall(r'[^()\s]+|[()]',src):
  if t=='(': stack.append([])
  elif t==')':
   x=tuple(stack.pop());stack[-1].append(x)
  else: stack[-1].append(t)
 n=sum(x[0]=='declare-const' for x in stack[0])
 R=[];S=None
 for a in stack[0]:
  if a[0]!='assert':continue
  op,L,RHS=a[1]
  c,u=expr(L);d,v=expr(RHS)
  coeff=[u.get(i,0)-v.get(i,0) for i in range(n)]; b=d-c
  if op=='=':
   assert coeff==[1]*n and S is None
   S=b;continue
  if op=='>=':coeff=[-x for x in coeff];b=-b
  elif op!='<=':raise ValueError(op)
  R.append((coeff,b))
 assert S is not None
 scales=[max(1,max(map(abs,a)),abs(b)/S) for a,b in R]
 A=np.array([ [x/s for x in a]+[-1] for (a,b),s in zip(R,scales)],dtype=float)
 B=np.array([b/s/S for (_,b),s in zip(R,scales)],dtype=float)
 for meth in ('highs-ds','highs-ipm'):
  z=linprog([0]*n+[1],A_ub=A,b_ub=B,A_eq=[[1]*n+[0]],b_eq=[1],bounds=(0,None),method=meth)
  if z.success:break
 if not z.success:return 'sat'
 if z.fun<=0:return 'sat'
 terms=[(Fraction(max(0.0,float(-y/s))),a,b) for (a,b),s,y in zip(R,scales,z.ineqlin.marginals) if y<0]
 if not terms: return 'sat'
 D=max(t.denominator for t,_,_ in terms)
 u=[0]*n;v=0
 for t,a,b in terms:
  w=t.numerator*(D//t.denominator)
  for i,x in enumerate(a):u[i]+=w*x
  v+=w*b
 if S*min(u)>v:return 'unsat'
 return 'sat'


smt_adapter.query = query
import profile_cert
standard_instance = profile_cert.instance
import geom_linear
for n in range(10, 12):
    assert profile_cert.check(n, True)
profile_cert.instance = standard_instance
for n in range(12, 21):
    assert profile_cert.check(n, True)
