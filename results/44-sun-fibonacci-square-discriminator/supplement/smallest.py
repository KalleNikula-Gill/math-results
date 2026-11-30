#!/usr/bin/env python3
"""Exact least square collision from complementary divisor pairs; finite proof of minimal n."""
from math import isqrt
from itertools import product
from independent import fibo

def primes(L):
    a=bytearray(b'\1')*(L+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(L)+1):
        if a[p]:a[p*p::p]=b'\0'*((L-p*p)//p+1)
    return [i for i in range(2,L+1) if a[i]]
PS=primes(isqrt(fibo(65)[0]))
def factor(M):
    f={}
    for p in PS:
        if p*p>M:break
        if M%p==0:
            e=0
            while M%p==0:M//=p;e+=1
            f[p]=e
    if M>1:f[M]=1
    return f

def divisors(f):
    ds=[1]
    for p,e in f.items():
        ds=[a*p**k for a in ds for k in range(e+1)]
    return ds

def collide(M,ff):
    T=[]
    for d in divisors(ff):
        e=M//d
        if d%2 and e%2:
            u,v=(min(d,e),max(d,e)) if d!=e else (d,3*d)
        else:
            u=d*(1+(d%2));v=e*(1+(e%2))
            if u==v:v*=2
            elif u>v:u,v=v,u
        assert u<v and (u%2)==(v%2) and u*v%M==0
        T.append(((v+u)//2,(v-u)//2,d,e))
    return min(T)

if __name__=='__main__':
    F=lambda j:fibo(j)[0]
    # Factor previous Fibonacci values by independent trial sieve.
    assert F(47)==2971215073
    assert F(65)==17167680177565
    assert factor(F(65))=={5:1,233:1,14736206161:1}
    n=(F(47)+1)//2;assert n==1485607537
    assert 14736206161>2*n-1
    prev=1
    hits=[]
    for j in range(1,66):
        M=F(j);f=factor(M);c=collide(M,f)
        if f=={M:1}:
            prev=M
            print('PRIME',j,M)
            continue
        n0=max(18,(prev+1)//2)
        b,a,_,_=c
        if b>n0:hits.append((n0,j,M,b,a))
        print('COMPOSITE_OR_ONE',j,M,'FACTOR',f,'GAP_START_N',n0,'FIRST_PAIR',a,b)
    assert hits and min(hits)[0]==n
    print('ALL_HITS',hits)
    print('MINIMAL_N',min(hits)[0], 'SMALLEST_MODULUS',min(hits)[2])
