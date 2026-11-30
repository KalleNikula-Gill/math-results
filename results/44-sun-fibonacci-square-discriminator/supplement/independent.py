#!/usr/bin/env python3
"""Independent fast-doubling + strong modular witness replay (no base 2)."""
from functools import lru_cache
from math import gcd,isqrt
@lru_cache(None)
def fibo(n):
    if not n:return 0,1
    a,b=fibo(n//2)
    c,d=a*(2*b-a),a*a+b*b
    return (d,c+d) if n%2 else (c,d)
def composite_witness(N):
    if N%2==0:return ('factor',2)
    e=N-1
    s=0
    while e%2==0:e//=2;s+=1
    for a in (3,5,7,11,13,17,19,23,29,31,37):
        g=gcd(a,N)
        if 1<g<N:return ('factor',g)
        z=pow(a,e,N)
        if z in (1,N-1):continue
        for _ in range(s-1):
            z=z*z%N
            if z==N-1:break
        else:return ('strong',a)
    raise AssertionError(N)
def execute(m):
    F=lambda i:fibo(i)[0]
    M=F(m)
    n=isqrt(M-1)
    assert n>17 and n*n<M<=(n+1)**2
    start=next(j for j in range(2,m+1) if F(j)>2*n-1)
    assert F(start-1)<=2*n-1<F(start)
    totals={}
    idx=[0]*(m+1)
    for p in range(2,isqrt(m)+1):
        if idx[p]:continue
        for j in range(p*p,m+1,p):idx[j]=p
    for i in range(start,m+1):
        N=F(i)
        if idx[i]:
            d=i//idx[i]
            assert 1<F(d)<N and gcd(F(d),N)==F(d)
            kind='index'
        else:
            kind=composite_witness(N)[0]
        totals[kind]=totals.get(kind,0)+1
    print('m',m,'start',start,'types',totals,'n',n,'M',M)
    print('diff_thres',2*n-1-F(start-1),F(start)-(2*n-1),'square_gap',M-n*n)
    print('Conclusion: least separating Fibonacci modulus <= M < every eligible Fibonacci prime.')
if __name__=='__main__':
    for m in (274,2970):execute(m)
