#!/usr/bin/env python3
from itertools import permutations
from math import gcd, isqrt

def factors(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1
    return out+[n] if n>1 else out

cert = {
 7:(2,2), 13:(4,None), 29:(9,4), 31:(10,9), 37:(4,3), 41:(2,8),
 61:(5,19), 157:(25,3), 181:(20,11), 421:(5,15), 661:(5,14),
 9:(3,3), 25:(11,11), 121:(17,16), 169:(29,36), 841:(31,31)
}
polys={9:1,25:2,121:1,169:2,841:2}
checks={}
count=[0,0]
for q in range(7,4097,2):
    f=factors(q)
    if len(f)!=1:continue
    p=f[0]; ext=q!=p; count[ext]+=1
    n=(q-1)//2; primes=factors(n)
    if (n-1)**2>q*(2**len(primes)-1)**2:continue
    assert q in cert
    if ext:
        c=polys[q]
        assert p*p==q and all((u*u+c)%p!=0 for u in range(p))
        def mul(x,y):
            a,b=x%p,x//p; d,e=y%p,y//p
            return (a*d-c*b*e)%p+((a*e+b*d)%p)*p
        def add1(x,sign):
            return (1+sign*(x%p))%p+((sign*(x//p))%p)*p
    else:
        def mul(x,y): return (x*y)%p
        def add1(x,sign): return (1+sign*x)%p
    def power(x,k):
        z=1
        while k:
            if k&1:z=mul(z,x)
            x=mul(x,x); k//=2
        return z
    for sign,h in zip((1,-1),cert[q]):
        if h is None:
            assert q==13 and sign==-1
            continue
        assert power(h,n)==1
        assert all(power(h,n//d)!=1 for d in primes)
        assert power(add1(h,sign),n)==p-1
    checks[q]=cert[q]
assert count==[561,29] and checks==cert
print('16 exceptional fields checked; 561 prime fields and 29 proper extension orders enumerated.')
H={i*i%13 for i in range(1,13)}
ordinary=distinct=0
for t in permutations(sorted(H-{1})):
    L=(1,)+t
    d=tuple((a-b)%13 for a,b in zip(L,L[1:]+L[:1]))
    if all(x and x not in H for x in d):
        ordinary+=1; distinct+=len(set(d))==len(L)
assert ordinary==6 and distinct==0
a=(1,9,4,12,10,3)
assert set(a)==H and tuple((x-y)%13 for x,y in zip(a,a[1:]+a[:1]))==(5,5,5,2,7,2)
print('F_13: 6 all-nonsquare directed cycles out of 120; none have distinct differences.')
Q=2**127-1
assert factors(127)==[127]
s=4
for _ in range(125):s=(s*s-2)%Q
assert s==0  # Lucas-Lehmer, so Q is prime
P=2476*Q+1
assert P==421269570248121817767657764000529045780053
assert Q*Q>P and pow(2,P-1,P)==1 and gcd(pow(2,2476,P)-1,P)==1 # Pocklington
assert factors(619)==[619]
n=(P-1)//2
assert n==2*619*Q and pow(4,n,P)==1
assert all(pow(4,n//ell,P)!=1 for ell in [2,619,Q])
assert pow(5,n,P)==pow(-3,n,P)==P-1
print('P =',P)
print('Cycle length =',n)
print('All adjacent sums and all directed differences each exhaust the nonsquare coset.')
