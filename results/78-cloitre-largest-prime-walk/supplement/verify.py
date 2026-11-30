#!/usr/bin/env python3
"""Exact replay of large-scale finite illustrations, not the asymptotic proof."""
from fractions import Fraction
from hashlib import sha256
from math import factorial, isqrt, prod
from pathlib import Path
import json
from prime_cert_verify import vfy


BASE=Path(__file__).resolve().parent


def check(b):
    if not b:
        raise ArithmeticError('certificate condition failed')


def primes(limit):
    return [p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1))]


def strong_failure(N,a=2):
    if N % 2 == 0:
        return N>2
    b,s=N-1,0
    while b%2==0:b//=2;s+=1
    x=pow(a,b,N)
    if x in (1,N-1):return False
    for _ in range(s-1):
        x=x*x%N
        if x==N-1:return False
    return True


def largest_prime_factor(n):
    p=2
    last=1
    while p*p<=n:
        while n%p==0:n//=p;last=p
        p+=1
    return max(n,last)


def small_seed():
    S=12000
    p=largest_prime_factor(S)
    times=[]
    for t in range(2,99):
        S+=p
        q=largest_prime_factor(S)
        if p!=q:times.append((t,p,q,S//p//q))
        p=q
    check(times==[(2,5,7,343),(3,7,13,132),(4,13,37,25),(5,37,163,2),(98,163,167,1)])
    check(not any(all(i%d for d in range(2,isqrt(i)+1)) for i in range(164,167)))
    check(98-163-167==-232)
    print('Seed 12000: five listed switches; consecutive-product regime begins at sum index 98 with C=-232.')


def exact_gap():
    a=10**100+371467
    b=10**100+373353
    for x,end in [(a,371467),(b,373353)]:
        take=json.loads((BASE/f'prime_{end}.json').read_text())
        check(vfy(take)==x)
    ps=primes(1000)
    trial=mr=0
    for z in range(a+1,b):
        if any(z%p==0 for p in ps):
            trial+=1
        else:
            check(strong_failure(z))
            mr+=1
    check(b-a==1886)
    n=a+b-2
    check(n==2*10**100+744818)
    check(n//2-a==942)
    # e^(7/3)>10 follows from a finite positive Taylor sum.
    check(sum(Fraction(7,3)**i/factorial(i) for i in range(8))>10)
    check(1+2+2>3 and n<3*10**100)
    check(4*(2+100*Fraction(7,3))<942)
    print('Exact consecutive primes: 10^100+371467 and 10^100+373353.')
    print(f'Every integer between them certified composite: {trial} proper factors, {mr} strong witnesses.')
    print('At n=2*10^100+744818: a_2(n)=10^100+371467, discrepancy -942 < -4*log(n).')


def crt_gap():
    c=json.loads((BASE/'scaled_9200.json').read_text())
    L=c['interval_length']
    pairs=c['cover']
    check(L==9200 and len(set(p for p,r in pairs))==len(pairs))
    for p,r in pairs:
        check(2<=p and 0<=r<p and all(p%d for d in range(2,isqrt(p)+1)))
    R=prod(p for p,r in pairs)
    A=sum(-r*(R//p)*pow(R//p,-1,p) for p,r in pairs)%R + R
    check(A>max(p for p,r in pairs))
    for j in range(L):
        check(any((A+j)%p==0 for p,r in pairs))
    center=A+L//2-1
    n=2*center-2
    st=str(n)
    check(L//2-1 > 2*len(st)*Fraction(7,3))
    print(f'CRT fixture: {len(pairs)} factors cover {L} integers; n has {len(st)} decimal digits.')
    print(f'n prefix/suffix {st[:20]} ... {st[-20:]}; SHA-256 {sha256(st.encode()).hexdigest()}.')
    print('At this n, |a_2(n)-n/2| >= 4599 > 2*log(n).')


if __name__=='__main__':
    small_seed()
    exact_gap()
    crt_gap()
