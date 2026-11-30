"""Independent integer replay of the arithmetic screen and all compact certificates."""
from fractions import Fraction as R
from math import gcd,isqrt,prod
from collections import Counter
from pathlib import Path
from field_model import Field,ps

def isprime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def check(q,r):
    M=q-1;P=prod(r);rt=isqrt(q-1)+1
    f=M//P*prod(x-1 for x in r)
    for m in range(1,len(r)+1):
        a=prod(R(x-1,x) for x in r[:m])
        b=1-sum(R(1,x) for x in r[m:])
        if b<=0:continue
        E=a*b*M;V=a*(1<<m)*(len(r)-m-1+2*b)*M
        if E<=1:continue
        assert E.denominator==V.denominator==1
        s=(R(E+(V-E)*rt,E-1)).__ceil__()
        t=s+(R(M,E-1)).__ceil__()
        if M>t and f-2>=t+R(2*s*s,M-t):return True
    return False

hard={};tot=0
for p in range(2,100001):
    if not isprime(p):continue
    q,e=p,1
    while q<=100000:
        if q>7:
            f=ps(q-1);tot+=1
            if not check(q,f):hard[q]=(p,e,len(f),prod(f))
        q*=p;e+=1
rows={q:(p,e,k,rad) for q,p,e,k,rad in
      (map(int,line.split()) for line in Path('hard_field_sizes.tsv').read_text().splitlines())}
assert rows==hard
print('Independent rational arithmetic screen:',tot,'field sizes,',len(hard),'unresolved')

count=Counter();done=set();tested11=set();F=None
for line in Path('exact_field_cycles.log').read_text().splitlines():
    cmd,*arg=line.split()
    if cmd=='DONE':break
    z=list(map(int,arg))
    if cmd=='FIELD':
        assert F is None
        q,p,e,param,rad=z
        assert q in hard and q not in done and (p,e,len(ps(q-1)),rad)==hard[q]
        F=Field(p,e,param);assert F.q==q and F.rad==rad
        seen=set()
    elif cmd=='END':
        assert F is not None and z==[F.q] and seen==set(range(F.rad))
        done.add(F.q);F=None
    else:
        assert F is not None
        M=F.M;P=F.isprim;E=F.exp
        if cmd=='NO':
            q,j,a,_=z
            assert F.q==q==11 and a==E[j]==2 and F.rad==10 and j not in seen
            # The independently checked forced 4-cycle, rather than a search failure.
            T={(u-a)%11 for u in (2,6,7,8)}-{0}
            N=lambda u:{w for w in range(1,11) if w!=u and u*w%11 in T}
            assert N(2)==N(9)=={3,8}
        else:
            j,*w=z
            assert j not in seen
            a=E[j]
            g=lambda u:P[F.add(a,E[u%M])]
            if cmd=='PAIR':
                s,t=w
                assert F.q%2 and s%2 and t%2 and 0<=s<M and 0<=t<M
                assert gcd((s-t)//2,M//2)==1 and g(s) and g(t)
            elif cmd=='TRIPLE':
                c,t=w
                assert F.q%2==0 and 0<=c<M and 0<t<M and gcd(t,M)==1
                assert g(c-t) and g(c) and g(c+t)
            elif cmd=='CYCLE':
                assert len(w)==M and set(w)==set(range(M))
                assert all(g(x+y) for x,y in zip(w,w[1:]+w[:1]))
            else:
                raise ValueError(cmd)
            if F.q==11:tested11.add(a)
        count[cmd]+=1
        seen.add(j)
assert F is None and done==set(hard) and count['NO']==1
assert tested11==set(range(1,11))-{2}
print('Verified nonzero shift orbits:',sum(count.values()), sorted(count.items()))
print('At q=11, actual shifts certified good:',sorted(tested11),'; sole obstruction 2')
C=[1,13,0,7,4,10,12,2,9,14,3,8,5,11,6]
assert set(C)==set(range(15)) and all(gcd(x+y,15)==1 for x,y in zip(C,C[1:]+C[:1]))
print('Explicit zero-shift exponent cycle for q=16 checked')

# Exact rational checks for the analytic cutoff, monotone normalized bounds.
P=[2,3,5,7,11,13,17,19,23]
primeprod=lambda k:prod(P[:k])
d=lambda k:R(prod(p-1 for p in P[:k]),primeprod(k))
assert (3*(1<<9)/d(9))**2<primeprod(9)
assert 714**2<primeprod(7) and 3114**2<primeprod(8)
for k,blow in [(6,R(48,100)),(7,R(42,100)),(8,R(37,100))]:
    assert 1-sum(R(1,p) for p in P[2:k])>=blow
def cutoff_row(radius,k,mu,h,tmax,allow,remain,C):
    h=R(h);mu=R(mu);xr=R(1,radius);M=radius*radius-1
    assert mu*M>1
    # The bound t/R below is decreasing for larger R, with mu fixed.
    upper=2*xr+(1+1/(mu*M-1))*(xr+(h-1)*(1+xr))+xr/(mu-R(1,M))
    assert upper <= tmax
    assert d(k)*(1-xr*xr)-2*xr*xr>=allow
    assert 1-xr*xr-tmax*xr>=remain
    assert R(2*tmax*tmax,1)/remain < C
    assert allow>tmax*xr+C*xr*xr
cutoff_row(316,1,R(1,2),2,4,R(49,100),R(98,100),33)
cutoff_row(316,6,R(16,100),33,34,R(189,1000),R(89,100),2600)
cutoff_row(714,7,R(14,100),R(968,21),48,R(179,1000),R(93,100),5000)
cutoff_row(3114,8,R(37,300),R(2296,37),64,R(170,1000),R(97,100),8500)
print('All analytic cutoff constants verified exactly')
