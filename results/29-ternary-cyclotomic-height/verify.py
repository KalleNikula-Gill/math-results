#!/usr/bin/env python3
"""Independent exact replays for the q=-2 mod p proof; standard library."""
import argparse
from math import gcd, isqrt
from random import Random

def prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))

def parameters(p, q):
    assert (q + 2) % p == 0
    ell, h = (q + 2)//p, (p - 1)//2
    if p < 7:
        a, w, u, v = 1, (ell + 1)//2, ell, h
        s = ell*p + (h - 1)*q - p - 2
    elif p % 6 == 1:
        b = (p - 1)//6
        a, w, u, v = 2*b+1, (ell*(4*b+1)-1)//2, b*(ell+1), 0
        s = 2*b*q
    elif p % 6 == 5:
        b = (p + 1)//6
        a, w, u, v = 2*b-1, (ell*(4*b-1)-1)//2, 4*b*ell-1, 0
        s = u*p-a*q
    else:
        raise AssertionError("unexpected prime")
    mod = p*q
    t = (p*w + q*(a*pow(q, -1, p) % p)) % mod
    U = (u*p + v*q) % mod
    assert gcd(t, mod) == 1 and 0 <= s < (p-1)*(q-1)
    return t, U, s

def semigroup_kaplan(p, q):
    # For 0 <= i < pq, [X^i] Phi_pq = R(i)-R(i-1), where
    # R(z) indicates that z is nonnegative and in p Z_{>=0}+q Z_{>=0}.
    # This tests the construction without using the signed-rectangle rows.
    n = p*q
    t, U, s = parameters(p, q)
    pinv = pow(p, -1, q)
    def repr_exists(z):
        return z >= 0 and ((z*pinv) % q)*p <= z
    def entry(m):
        i = (U-t*m) % n
        if i > s: return 0
        return int(repr_exists(i))-int(repr_exists(i-1))
    return sum(entry(m)-entry(m+q) for m in range(p))

def explicit_prime_and_exponent(p, q):
    mod, F = p*q, (p-1)*(q-1)
    t, U, s = parameters(p, q)
    r = pow(t, -1, mod)
    while r <= mod + F or not prime(r):
        r += mod
    K = s*r + r*(U-s)%mod
    assert 0 <= K <= F*(r-1)
    return r, K

def direct_ternary_product(p, q):
    # Exact raw coefficient of the product quotient for Phi_pqr,
    # independent of both the Kaplan reduction and signed binary blocks.
    r, K = explicit_prime_and_exponent(p, q)
    pq, pr, qr = p*q, p*r, q*r
    assert K < p*q*r
    z = 0
    cache = {}
    def count(i):
        if i < 0: return 0
        if i not in cache:
            cache[i] = sum(
                (i-c*qr-b*pr)//pq+1
                for c in range(i//qr+1)
                for b in range((i-c*qr)//pr+1)
            )
        return cache[i]
    for mask in range(8):
        numerator_exponent = sum(x for i,x in enumerate((p,q,r)) if mask >> i & 1)
        z += (-1)**mask.bit_count()*count(K-numerator_exponent)
    return r, K, z

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--p-max', type=int, default=301)
    ap.add_argument('--ell-max', type=int, default=501)
    ap.add_argument('--random-tests', type=int, default=300)
    args=ap.parse_args()
    samples=((3,7),(5,13),(7,19),(11,31),(13,37),(17,83),(19,131),
             (23,67),(37,109),(43,127),(47,139),(53,157),(61,181),(67,199),
             (101,503),(139,971),(257,769))
    for p, q in samples:
        assert prime(p) and prime(q) and q%p==p-2, (p,q)
        r,K,v=direct_ternary_product(p,q)
        assert v == (p+1)//2 == semigroup_kaplan(p,q)
        print(f"raw ternary: p={p} q={q} r={r} K={K} coefficient={v}")
    n=0
    for p in range(3, args.p_max+1, 2):
        if not prime(p): continue
        for ell in range(3,args.ell_max+1,2):
            q=ell*p-2
            if not prime(q): continue
            assert semigroup_kaplan(p,q)==(p+1)//2,(p,q)
            n+=1
    print(f"{n} exhaustive pair replays, p<={args.p_max}, ell<={args.ell_max}")
    rng=Random(2247)
    for j in range(args.random_tests):
        p=rng.randrange(1001,20000)|1
        while not prime(p): p+=2
        ell=rng.randrange(3,1000)|1
        while not prime(ell*p-2): ell+=2
        q=ell*p-2
        assert semigroup_kaplan(p,q)==(p+1)//2,(p,q)
    print(f"{args.random_tests} seeded large pair replays")
if __name__ == '__main__':
    main()
