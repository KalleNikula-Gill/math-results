#!/usr/bin/env python3
"""Exact verification of the finite portion of PROOF.md, Python 3 standard library."""
from array import array
from math import isqrt

FIRST, LAST = 1_340, 1_000_000
limit = LAST + LAST // 40
sieve = bytearray(b"\x01") * (limit + 1)
sieve[0:2] = b"\x00\x00"
for p in range(2, isqrt(limit) + 1):
    if sieve[p]:
        sieve[p*p::p] = b"\x00" * ((limit - p*p) // p + 1)

odd_primes = [p for p in range(3, 132, 2) if sieve[p]]
worst_p = 0
for n in range(79, FIRST**2):
    for p in odd_primes:
        q, r = divmod(n, p)
        if r + q % p >= p:
            worst_p = max(worst_p, p)
            break
    else:
        raise AssertionError(f"no witness in tested prime list for {n}")
print(f"Direct exact checks: N = 79..{FIRST**2-1:,}; maximum least witness {worst_p}.")

pi = array("I", [0])
for f in sieve[1:]:
    pi.append(pi[-1] + f)
least = None
for t in range(FIRST, LAST + 1):
    b = t + t // 40
    failures = 1 + (b - t)**2 // b
    primes = pi[b] - pi[t+1]
    margin = primes - failures
    if margin <= 0:
        raise AssertionError((t, b, primes, failures))
    if least is None or margin < least[0]:
        least = (margin, t, b, primes, failures)
print(f"All {LAST-FIRST+1:,} square-root bins verified; minimum "
      f"(margin, t, b, primes, failure bound) = {least}.")
