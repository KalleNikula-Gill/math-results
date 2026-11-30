"""Exact verifier for the full Somu–Tran conjecture; Python stdlib only."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

P=17
COMMON=(12,16,20,24,30,32,40,48,60,64,80,96,120,128,160,192)
BASES={4:(30,78,150,390), 8:(18,30,54,78,90,150,162,234,270), **{s:COMMON for s in (5,6,7,10)}}
ALPHA={4:F(1,6),8:F(1,2),**{s:F(10,9) for s in (5,6,7,10)}}

def polygonal(s,x):return (s-2)*x*(x-1)//2+x

def factor(n):
    z=2
    while z*z<=n:
        if n%z==0:
            e=0
            while n%z==0: n//=z; e+=1
            yield z,e
        z+=1
    if n>1:yield n,1

def sigma(n):
    r=1
    for p,e in factor(n):r*=(p**(e+1)-1)//(p-1)
    return r

def practical(n):
    if n<=0:return False
    z=1
    for p,e in factor(n):
        if p>z+1:return False
        z*=(p**(e+1)-1)//(p-1)
    return True

def digit_table(parity):
    cap=72 if parity else 29
    small_grids=[(u,v) for u in range(9) for v in range(9) if u*u+v*v<=cap]
    linear={}
    for l in range(1,P):
        linear[l]=[(u,v) for u,v in small_grids
                   if len({(i+l*j)%P for i in range(u+1) for j in range(v+1)
                           if not parity or (i+j)%2==0})==P]
    out=[]
    for t in range(P):
       opts=[(u*u+v*v,a,b,u,v) for a,b in product(range(1,P),repeat=2) if (a*a+b*b)%P==t
             for u,v in linear[b*pow(a,-1,P)%P]]
       assert opts,(parity,t)
       _,a,b,u,v=min(opts)
       out.append((a,b,u,v))
    for t,(a,b,u,v) in enumerate(out):
       assert (a*a+b*b)%P==t
       assert u*u+v*v<=cap
       assert {(a*i+b*j)%P for i in range(u+1) for j in range(v+1)
               if not parity or (i+j)%2==0}==set(range(P))
    return out

def ceil(x):return -(-x.numerator//x.denominator)

def check_ladder(s):
    M=BASES[s]; alpha=ALPHA[s]; d=F(s-2,2)
    assert list(M)==sorted(set(M))
    assert all(practical(m) and sigma(m)>=16 and all(p<17 for p,_ in factor(m)) for m in M)
    for m in M:
      law=dict(factor(m))
      assert set(law)<={2,3,5,13}
      if s in (4,8):assert law[2]==1
      if s!=8:assert law.get(3,0)<=1
    bound=d*F(45 if s%2==0 else 128,289)
    first_m=M[0]*17**2
    assert bound+F(1,first_m)<alpha
    assert all(F(sigma(m),m)*F(18,17)>=2 for m in M)
    assert all(alpha * F(b,a)**2<=2 for a,b in zip(M,M[1:]+(17*M[0],)))
    return ceil(alpha*first_m**2)

def modular_window(s,m):
    # Find a box 0<=x,y<=b containing every residue; each cost <=2P_s(b).
    assert practical(m)
    seen=bytearray(m); amount=0; vals=[]
    for b in range((2 if s%2 else 1)*m):
        w=polygonal(s,b)%m; vals.append(w)
        for v in vals:
            r=(w+v)%m
            if not seen[r]:
                seen[r]=1;amount+=1
        if amount==m:
            return m+2*polygonal(s,b),m*(sigma(m)+1),b
    raise AssertionError(('modulus not covered',s,m))

def explicit(s,n):
    ps=[]
    x=0
    while polygonal(s,x)<n:
        ps.append(polygonal(s,x));x+=1
    for i,x in enumerate(ps):
        for y in ps[:i+1]:
            if x+y>=n:break
            if practical(n-x-y):return True
    return False

def run():
    for parity in (False,True):
        print('digit table',parity,digit_table(parity))
    for s in BASES:
        first=check_ladder(s)
        data=[(*modular_window(s,m*17**k),m*17**k) for m in BASES[s] for k in (0,1)]
        # Cover by the finite bridging windows plus the proven infinite ladder.
        intervals=sorted((lo,hi) for lo,hi,b,m in data if lo<=hi)
        cur=1; missing=[]
        for lo,hi in intervals+[(first,first)]:
            if lo>first:break
            if cur<lo:
                missing.extend(range(cur,lo))
            cur=max(cur,hi+1)
            if cur>=first:break
        if cur<first:missing.extend(range(cur,first))
        assert all(explicit(s,n) for n in missing)
        print('s',s,'infinite ladder from',first,'exact windows',len(intervals),
              'individually verified',len(missing),'max',max(missing,default=0),
              'smallest window',intervals[0])
if __name__=='__main__':run()
