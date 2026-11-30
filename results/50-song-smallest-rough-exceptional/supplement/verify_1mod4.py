#!/usr/bin/env python3
"""Reproduce exact numerical examples for the constrained divisor-count theorem."""
import argparse
from math import gcd, isqrt, prod

def prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    return all(n % j for j in range(3, isqrt(n) + 1, 2))

def sieve(n):
    flag = bytearray(b'\1') * (n + 1)
    flag[:2] = b'\0\0'
    for i in range(2, isqrt(n) + 1):
        if flag[i]:
            flag[i*i::i] = bytes((n-i*i)//i + 1)
    return flag

def ndigits(n):
    d = ((n.bit_length()-1)*301029995663981195)//10**18+1
    b = 10**(d-1)
    while n < b: d -= 1; b //= 10
    while n >= 10*b: d += 1; b *= 10
    assert 10**(d-1) <= n < 10**d
    return d

def example(q):
    assert prime(q)
    t=5**q
    assert t % 4 == 1
    flags=sieve(t)
    k=flags[1::4].count(1)+1
    r=t+4
    while not prime(r): r+=4
    N=q**k
    a,b=t**(q-1),r**(q-1)
    assert gcd(a,b)==1 and a<b
    print(f'q={q}, 5^q={t}, allowed primes <= 5^q: {k-1}, k={k}, B_k={r}, digits(N)={ndigits(N)}')
    if q<=5: print(f'N={N}')
    if q<=7:
        bases=[i for i in range(5,t,4) if flags[i]]
        G=prod(bases+[r])**(q-1)
        H=5**(q*q-1)*prod(bases[1:])**(q-1)
        assert q*q*q**(k-2)==N
        assert H*b==G*a and H<G
        print(f'digits(G)={ndigits(G)}, digits(H)={ndigits(H)}, H/G={a}/{b}')
        if q==2: print(f'G={G}, H={H}')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('q',nargs='*',type=int,default=[2,3,5,7,11])
    for q in ap.parse_args().q:
        example(q)
