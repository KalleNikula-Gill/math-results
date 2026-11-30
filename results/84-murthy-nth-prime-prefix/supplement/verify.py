#!/usr/bin/env python3
"""Offline standard-library replay for A088104's finite and giant witnesses."""
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path


def primes_up_to(n):
    a=bytearray(b'\x01')*(n+1)
    a[0:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p::p]=b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]


def trial_prime(n):
    return n >= 2 and all(n%p for p in range(2,isqrt(n)+1))


def verify():
    small_witnesses = (2,31,503,7001,11003,130003)
    primes = primes_up_to(7927)
    assert len(primes)==1001
    for n,W in enumerate(small_witnesses,1):
        p=primes[n-1]
        assert len(str(W))==n and str(W).startswith(str(p)) and trial_prime(W)
        print(f"n={n} p_n={p} prime witness={W}")

    e,n,p,offset=2203,1001,primes[-1],290
    assert trial_prime(e) and p==7927
    M=(1<<e)-1
    s=4
    for _ in range(e-2):
        s=(s*s-2)%M
    assert s==0
    print(f"Lucas-Lehmer passed for 2^{e}-1")
    w=10**(n-len(str(p)))
    X=p*w
    k=(X-1+2*M-1)//(2*M)
    N=2*M*(k+offset)+1
    assert X <= N < X+w
    assert (N-1)%M==0 and M*M>N
    assert pow(2,N-1,N)==1
    assert gcd(pow(2,(N-1)//M,N)-1,N)==1
    decimal=str(N)
    assert len(decimal)==n and decimal.startswith(str(p))
    assert (Path(__file__).parent/"sample_1001.txt").read_text() == (
        f"n={n} prefix={p} offset={offset}\n{decimal}\n"
    )
    print(f"Pocklington passed for {n}-digit prime with prefix p_{n}={p}")
    print("SHA-256 of decimal witness:",sha256(decimal.encode()).hexdigest())


if __name__=="__main__":
    verify()
