#!/usr/bin/env python3
"""Certify least positive k for all three literal square-form prime hits."""
from math import gcd, isqrt
from pathlib import Path
import json
from verify import verify_mersenne, verify_certificate, check


def strong_failure(N,a):
    if 1 < gcd(N,a) < N:
        return True
    d, v = N-1, 0
    while d % 2 == 0:
        d //= 2
        v += 1
    z = pow(a,d,N)
    if z in (1,N-1):
        return False
    for _ in range(v-1):
        z = z*z % N
        if z == N-1:
            return False
    return True


base=Path(__file__).resolve().parent
certs=json.loads((base/'square_certificates.json').read_text())
small=[p for p in range(2,1000) if all(p%d for d in range(2,isqrt(p)+1))]
for c in certs:
    h,k=c['h'],c['parameter']
    check(c['family']=='square' and k % 6 == 0)
    M=verify_mersenne(h)
    verify_certificate(c,M)
    check(M%2==1 and M%3==1 and M-1>3)
    divisors=witnesses=0
    for j in range(6,k,6):
        N=j*j*M-1
        if any(N % p == 0 for p in small):
            divisors += 1
        else:
            check(any(strong_failure(N,a) for a in small[:12]),
                  f'no certified compositeness witness for {h},{j}')
            witnesses += 1
    print(f"EXACT least k for h={h} is {k}: smaller multiples of 6 rejected by "
          f"{divisors} proper factors and {witnesses} strong witnesses.")
