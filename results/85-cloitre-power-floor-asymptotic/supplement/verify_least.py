#!/usr/bin/env python3
"""Exact finite verification of the first violation. No floating point."""
from math import isqrt

def prime_table(L):
    t=bytearray(b'\1')*(L+1)
    t[:2]=b'\0\0'
    for p in range(2,isqrt(L)+1):
        if t[p]:
            t[p*p::p]=b'\0'*(1+(L-p*p)//p)
    return [i for i in range(L+1) if t[i]]


def first_violation():
    ps=prime_table(30000)
    for n,p_n in enumerate(ps,1):
        if n<2:continue
        lim=p_n-n
        if (n+1)**lim<n**(lim+1):
            continue  # even the largest allowed lower floor is < n
        lo,hi=0,lim
        while hi-lo>1:
            j=(lo+hi)//2
            if (n+1)**j>=n**(j+1):hi=j
            else:lo=j
        x,y=(n+1)**hi,n**hi
        k0=hi
        for k in range(k0,lim+1):
            a=x//y
            x*=n+1;y*=n
            b=x//y
            if n*b==(n+1)*a:
                return n,p_n,k0,k,a,b
    raise AssertionError('no violation found')

if __name__=='__main__':
    n,p_n,k0,k,a,b=first_violation()
    print(f'EXACT first violation: n={n}, p_n={p_n}, k₀={k0}, a(n)={k}, floors {a},{b}.')
    symbol = '<' if k+n < p_n else '='
    print(f'a(n)+n={k+n} {symbol} p_n={p_n}.')
