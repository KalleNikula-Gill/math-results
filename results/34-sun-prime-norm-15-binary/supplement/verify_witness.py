#!/usr/bin/env python3
"""Exact, self-contained A301534 certificate replay, Python standard library only."""
import json
import math
import sys

def prime_by_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % a for a in range(3, math.isqrt(n)+1, 2))

def check(cert):
    p = int(cert["prime"])
    if p <= 7 or p % 12 != 7:
        raise ValueError("Target is not in the claimed progression")
    factors = [int(q) for q in cert["p_minus_one_factors"]]
    g = int(cert["lucas_base"])
    if math.prod(factors) != p-1 or not all(prime_by_trial(q) for q in factors):
        raise ValueError("Incomplete or incorrect prime factorization of P−1")
    if pow(g, p-1, p) != 1 or any(math.gcd(pow(g, (p-1)//q, p)-1,p) != 1 for q in set(factors)):
        raise ValueError("Lucas prime certificate failed")
    blocks = [int(x) for x in cert["blockers"]]
    shifts = []
    s = 15
    while s <= p:
        shifts.append(s)
        s *= 2
    if len(blocks) != len(shifts):
        raise ValueError("Wrong number of exponents; every nonnegative residual is required")
    for e, (s, q) in enumerate(zip(shifts, blocks)):
        if not prime_by_trial(q) or q % 3 != 2:
            raise ValueError(f"e={e}: blocker is not a certified inert prime")
        n = p - s
        if n <= 0 or n % q:
            raise ValueError(f"e={e}: zero residual or nondivisor")
        v = 0
        while n % q == 0:
            n //= q
            v += 1
        if v % 2 == 0:
            raise ValueError(f"e={e}: even valuation")
    print(f"Verified prime {p} and all {len(shifts)} shift obstructions.")
    print(f"Lucas base {g}; P−1 = {' * '.join(map(str,factors))}.")
    return p

if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv)>1 else "WITNESS.json"
    with open(path, encoding="utf-8") as f:
        check(json.load(f))
