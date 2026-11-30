"""Pure-Python verifier for exact A077214 gaps at large integers."""
from math import gcd, prod, isqrt
import json,sys

def prime_small(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

def jacobi(a,n):
    assert n>0 and n%2==1
    a%=n;s=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):s=-s
        a,n=n,a
        if a%4==n%4==3:s=-s
        a%=n
    return s if n==1 else 0

def modpowpair(a,e,D,n):
    v=(1,0)
    def mult(a,b):
        x,y=a; z,w=b
        return ((x*z+D*y*w)%n,(x*w+y*z)%n)
    while e:
        if e&1:v=mult(v,a)
        a=mult(a,a);e//=2
    return v

def cube_certificate(n,F,r,a):
    """Partial Pocklington factored part F, a pure power of the prime r."""
    assert prime_small(r) and 1<F and n<F**3 and (n-1)%F==0
    y=F
    while y%r==0:y//=r
    assert y==1
    assert pow(a,n-1,n)==1
    assert gcd(pow(a,(n-1)//r,n)-1,n)==1
    # Any prime factor of n is 1 mod F. If n is composite, it has
    # exactly two prime factors 1+sF and 1+tF. The bound n<F^3
    # gives s*t<F and hence s+t<=F, pinning down their sum.
    R=(n-1)//F
    S=(R-1)%F+1
    P=(R-S)//F
    assert (R-S)%F==0
    D=S*S-4*P
    assert P<=0 or D<0 or isqrt(D)**2!=D

def plus_certificate(n,ell,D,u,v):
    """A Lucas N+1 certificate with the already proved large prime ell."""
    assert (n+1)%ell==0 and n<(ell-1)**2 and gcd(D,n)==1 and n%2==1
    a=(u,v)
    assert (u*u-D*v*v)%n==1
    assert modpowpair(a,n+1,D,n)==(1,0)
    u0,v0=modpowpair(a,(n+1)//ell,D,n)
    assert gcd(n,u0-1,v0)==1

def verify(d):
    A0,B0=d["a_primes"],d["b_primes"]
    h=d["gap"]; r0=d["square_prime"]
    assert A0==[p for p in range(2,h) if prime_small(p)] and prime_small(h)
    assert len(A0)==len(B0)==len(set(B0)) and all(prime_small(p) for p in B0)
    assert prime_small(r0)
    A,B=prod(A0),prod(B0)
    x,y,p,ell,q=(int(d[k]) for k in ("x","y","predecessor","ell","q"))
    assert x-1==p and x+1==B*q and x==A*ell and y==x+h
    assert ell>max(A0) and q>max(B0) and p>7
    # Two independent N-1 tests, then the N+1 test depending on ell.
    for n,key in ((ell,"cert_ell"),(q,"cert_q")):
        F,r,a=map(int,d[key]);cube_certificate(n,F,r,a)
    D,u,v=map(int,d["cert_p"]);plus_certificate(p,ell,D,u,v)
    assert gcd(x,y)==1 and y%(r0*r0)==0
    assert all(gcd(x,x+j)>1 for j in range(2,h))
    print(f"EXACT REPLAY: {len(str(x))} digits, gap {h}.")
    print("x =",x)
    print("y =",y)
    print("x-1 is prime; x and x+1 have",len(A0)+1,"distinct prime factors each.")
    print("The successor is divisible by",r0,"squared.")

if __name__=="__main__":
    for f in (sys.argv[1:] or ["huge53.json","huge103.json"]):
        verify(json.load(open(f)))
