"""Reconstruct both DFA tables in BoundaryGame.lean; not needed to check or trust the proof."""
# DFA state finished-block summary: (allL, prefix parity, suffix parity, length parity);
# pending current block: H class and V class 0,1,2(even),3(odd>1)
from collections import deque
init=(1,0,0,0,0,0)
def inc(a):return (1,2,3,2)[a]
def flush(s):
 A,p,r,e,a,b=s
 if not b:return A,p,r,e
 l=a==1 and b%2;rgt=b==1 and a%2
 return (int(A and l),p^int(A and l),int(rgt and not (A and l))*(1-r),e^(a%2)^(b%2))
def tr(s,c):
 A,p,r,e,a,b=s
 if c==0:
  if b:A,p,r,e=flush(s);a=b=0
  a=inc(a)
 elif a:b=inc(b)
 return A,p,r,e,a,b
def out(s):
 A,p,r,e=flush(s)
 return e==0 and r==p
def gen(ini,fun):
 tab=[ini];idx={ini:0};ts=[]
 for x in tab:
  succ=[]
  for b in [0,1]:
   y=fun(x,b)
   if y not in idx:idx[y]=len(tab);tab.append(y)
   succ.append(idx[y])
  ts.append(succ)
 return tab,ts
ss,tt=gen(init,tr)
def quotient(tt,o):
 cls=o[:]
 while True:
  key=[(o[i],*(cls[k] for k in t)) for i,t in enumerate(tt)]
  uni={k:n for n,k in enumerate(dict.fromkeys(key))}
  ns=[uni[k] for k in key]
  if ns==cls:break
  cls=ns
 n=max(cls)+1
 return [[cls[j] for j in tt[cls.index(i)]] for i in range(n)],[o[cls.index(i)] for i in range(n)]
t,o=quotient(tt,[int(out(s)) for s in ss])
print('DFA',len(t),flush=True)
def nxt(s,b):
 q,ds,fmt,par=s
 q1=t[q][b];d=frozenset({q}|{t[p][b] for p in ds})
 fmt= (1 if b==0 else 3) if fmt==0 else (3 if fmt==3 else 1 if b==0 else 2)
 return q1,d,fmt,1-par
cs,ct=gen((0,frozenset(),0,0),nxt)
print('aug',len(cs),flush=True)
for q,ds,f,par in cs:
 if f in (0,2):assert (not any(o[i] for i in ds))==bool(o[q]) and (not o[q] or not par)
# Only track existence of accepting deletions via minimized DFA of predecessor language.
dt,do=quotient(ct,[int(any(o[i] for i in ds)) for _,ds,_,_ in cs])
print('predmin',len(dt))
O=sum(x<<i for i,x in enumerate(o))
def pre(m,b):return sum(((m>>t[i][b])&1)<<i for i in range(len(t)))
def rnext(s,b):
 g,d,fmt,par=s
 return pre(g,b),g|pre(d,b), ((1 if b==1 else 3) if fmt==0 else (3 if fmt==3 else 1 if b==1 else 2)),1-par
rs,rt=gen((O,0,0,0),rnext)
print('reverse aug',len(rs))
print('17-state transitions',t,'accept bits',o)
for i,(r,edges) in enumerate(zip(rs,rt)): print(i,*r,*edges)
