#!/usr/bin/env python3
"""Self-contained finite-range certificate: decades-long gaps are covered
by twenty or so certified primes, not an assumption about all intervening primes."""
from math import isqrt
from sys import argv

def allowed(q):
    return q+12*(q//4)

def prime(n):
    if n < 2: return False
    if n % 2 == 0:return n==2
    if n % 3 == 0:return n==3
    L=isqrt(n)
    for a in range(5,L+1,6):
        if n%a==0 or (a+2<=L and n%(a+2)==0):return False
    return True

def make(first,cutoff):
    ch=[first]
    while ch[-1]<cutoff:
        p=allowed(ch[-1])
        while p>ch[-1] and not prime(p):p-=12
        assert p>ch[-1]
        ch.append(p)
    return ch

def verify(ch,cutoff):
    assert ch[0] in (5,7,11,13)
    assert ch[-1]>=cutoff
    assert all(prime(p) for p in ch)
    assert all(a<b<=allowed(a) and (b-a)%12==0 for a,b in zip(ch,ch[1:]))

if __name__=='__main__':
    cutoff=int(argv[1]) if len(argv)>1 else 10**12
    for a in (13,5,7,11):
        t=make(a,cutoff)
        verify(t,cutoff)
        print(f'class {a%12}, {len(t)} prime checkpoints: '+', '.join(map(str,t)))
    print('Four exact verified covering chains up to',cutoff)
