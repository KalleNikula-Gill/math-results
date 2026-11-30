"""Replay exact large numerical examples for the Pirc factor-count theorem."""
from collections import Counter
from fractions import Fraction
from math import gcd,isqrt,prod
from functools import lru_cache
import json,sys

def plus(P,Q,B):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z and y==-w:return None
    l=(3*x*x+B)/(2*y) if x==z else (w-y)/(z-x)
    xx=l*l-x-z
    return xx,l*(x-xx)-y

def elliptic_denominator(K,m):
    P=tuple(map(Fraction,(1,3) if K==2 else (9,45)))
    X=None
    while m:
        if m&1:X=plus(X,P,4*K)
        m//=2
        if m:P=plus(P,P,4*K)
    x,y=X
    d=isqrt(x.denominator)
    assert d*d==x.denominator and isqrt(x.numerator)**2==x.numerator
    assert y*y==x*x*x+4*K*x
    return d

def all_square_difference_pairs(K,f):
    assert prod(p**e for p,e in f.items())==K
    bound=isqrt(K)
    A=[]
    for p,e in sorted(f.items(),reverse=True):
        A.append([p**i for i in range(e+1)])
    squares={n*n%64 for n in range(64)}
    M=[]
    def visit(k,a):
        if k==len(A):
            b=K//a
            delta=b-a
            if delta%64 in squares and isqrt(delta)**2==delta:
                M.append((a,b))
            return
        for v in A[k]:
            s=a*v
            if s>bound:break
            visit(k+1,s)
    visit(0,1)
    return sorted(M)

def check(C):
    P={int(k):v for k,v in C["prime_proofs"].items()}
    @lru_cache(None)
    def iscertprime(p):
        if p==2:return True
        assert p>2 and p%2==1
        row=P[p];a=row["a"];F=row["factors"]
        assert prod(F)==p-1 and all(iscertprime(q) for q in set(F))
        assert pow(a,p-1,p)==1
        assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in set(F))
        return True

    for row in C["cases"]:
        K0,m,s,K=(int(row[k]) for k in ("K0","index","s","K"))
        f={int(p):e for p,e in row["factorization"].items()}
        assert all(iscertprime(p) for p in f)
        assert K==K0*s**4 and s==elliptic_denominator(K0,m)
        M=all_square_difference_pairs(K,f)
        assert M==[tuple(map(int,x)) for x in row["pairs"]]
        count=sum(1 if a==b else 2 for a,b in M)
        assert count==row["ordered_count"]
        print("K0",K0,"index",m,"digits",len(str(K)),"ordered count",count)
        print("K =",K)
        for a,b in M: print("a,b =",a,b)
    print("All large examples verified.")

if __name__=="__main__":
    check(json.load(open(sys.argv[1] if len(sys.argv)>1 else "concrete_certificate.json")))
