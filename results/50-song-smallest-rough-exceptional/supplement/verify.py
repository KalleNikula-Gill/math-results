#!/usr/bin/env python3
"""Exact examples and prime-count certificates for the A331613 proof."""
from math import gcd,isqrt,prod
import argparse

def is_prime(m):
    if m<=1:return False
    if m%2==0:return m==2
    return all(m%d for d in range(3,isqrt(m)+1,2))

def sieve(n):
    flags=bytearray(b'\x01')*(n+1)
    flags[:2]=b'\x00\x00'
    for q in range(2,isqrt(n)+1):
        if flags[q]:
            a=q*q
            flags[a::q]=bytes((n-a)//q+1)
    return flags

def digit_count(n):
    # Rational lower estimate for log10(2) and exact correction.
    d=((n.bit_length()-1)*301029995663981195)//10**18+1
    step=10**(d-1)
    while n<step:d-=1;step//=10
    while n>=10*step:d+=1;step*=10
    return d

def witness(p):
    assert is_prime(p)
    T=1<<p
    flags=sieve(T)
    r=flags.count(1)+1
    last=T+1
    while not is_prime(last):last+=2
    assert last>T
    N=p**r
    Hnum=T**(p-1);Gden=last**(p-1);common=gcd(Hnum,Gden)
    assert common==1 and Hnum<Gden
    print(f'p={p}, pi(2^p)={r-1}, k={r}, q_k={last}, digits(N)={digit_count(N)}')
    if p<=11:
        primes=[q for q in range(2,T+1) if flags[q]]
        G=prod(primes+[last])**(p-1)
        H=(2**(p*p-1))*prod(primes[1:])**(p-1)
        assert H*Gden==G*Hnum and H<G
        assert prod([p]*r)==prod([p*p]+[p]*(r-2))==N
        print(f'N={N}')
        print(f'digits(G)={digit_count(G)}, digits(H)={digit_count(H)}')
        print(f'H/G={Hnum}/{Gden}')
        if p<=5: print(f'G={G}, H={H}')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('p',nargs='*',type=int,default=[2,3,5,7,11,13,23])
    for p in ap.parse_args().p:witness(p)
