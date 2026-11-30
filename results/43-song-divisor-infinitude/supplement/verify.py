"""Exact integer replay of the witnesses and modular obstruction table."""
from math import gcd, isqrt

def prime_small(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

assert all(map(prime_small,(127,199,449,67,17,73,137,1553)))
Q=(1<<127)-1
s=4
for _ in range(125):
    s=(s*s-2)%Q
assert s==0   # Lucas-Lehmer, with the exponent 127 prime
r=8778*Q+1
u=pow(2,8778,r)
assert pow(u,Q,r)==1 and gcd(u-1,r)==1 and Q*Q>r
# Every prime l|r has ord_l(u)=Q, hence l>Q>sqrt(r); r is prime.
assert u==76544427844826202397484507700770853872739
assert r==1493499308415998916140751152018030680071607
print('Q:',Q)
print('certified r:',r)
print('Lucas-Lehmer residue:',s,'order witness:',u)
print('exact N:',2*449**2*r)
assert 2*449**2*r==602181908151947594985783145995974006266232085614
assert 2*449**2*199==80237198
assert gcd(199,528)==1

# For every r in this progression, r-1 ≡ 198 modulo both 66 and 16.
# Verify with a canonical representative and with the large explicit witness.
for r in (199,r):
    assert r%528==199 and r%4==3
    f=r-1
    for (a,b,c),ell,kind,expected in [
        ((448,448,f),67,'P',33),((448,f,448),17,'P',8),((f,448,448),17,'R',16)]:
        assert 528%(ell-1)==0 and c%(ell-1)==0
        t=pow(2,a-2,ell)*pow(3,b,ell)%ell
        assert t==expected
        assert ((2*t+1) if kind=='P' else (t+1))%ell==0
        if r==199:
            w={(67,'P'):73,(17,'P'):137,(17,'R'):1553}[ell,kind]
            # Exceptional source prime S=ell. Even P is not prime in these three cases.
            x=pow(2,a-2,w)*pow(3,b,w)*pow(ell,c,w)%w
            assert (2*x+1)%w==0
        print('obstruction',r,ell,kind,t)
print('All arithmetic certificates passed.')
