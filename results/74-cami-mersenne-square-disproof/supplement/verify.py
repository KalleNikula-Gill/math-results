#!/usr/bin/env python3
"""All primality verifications in Python integers, no imported math packages."""
from math import gcd, isqrt
from pathlib import Path
import json
import sys


def check(condition, explanation="certificate condition failed"):
    if not condition:
        raise ArithmeticError(explanation)


def mul(z, w, N, D):
    x, y = z
    u, v = w
    return (x*u + D*y*v) % N, (x*v + y*u) % N


def power(z, exponent, N, D):
    result = 1, 0
    while exponent:
        if exponent & 1:
            result = mul(result, z, N, D)
        exponent >>= 1
        if exponent:
            z = mul(z, z, N, D)
    return result


def alpha(N, D, a):
    check(gcd(N, 2*D*(a*a-D)) == 1, "quadratic ring parameters not units")
    inv = pow(a*a-D, -1, N)
    z = ((a*a+D)*inv % N, 2*a*inv % N)
    check((z[0]*z[0]-D*z[1]*z[1]) % N == 1, "wrong norm")
    return z


def verify_mersenne(h):
    check(h >= 3 and h % 2 == 1)
    check(all(h % d for d in range(2, isqrt(h)+1)), 'exponent not prime')
    M = (1 << h)-1
    s = 4
    for _ in range(h-2):
        s = (s*s-2) % M
    check(s == 0, "nonzero Lucas–Lehmer residue")
    return M


def proper_order(N, D, z, ell):
    x, y = power(z, (N+1)//ell, N, D)
    return gcd(gcd(N, x-1),y) == 1


def verify_certificate(c, M):
    h, t, D, a = [c[key] for key in ('h','parameter','D','a')]
    check(M == (1<<h)-1)
    if c['family'] == 'square':
        N = t*t*M-1
        check(t>=1 and (M-1)**2>N)
        order_factors = [M]
    elif c['family'] == 'square_power':
        check(t >= 0)
        k = 6 << t
        N = k*k*M-1
        check(N+1 == (9*M)<<(2*t+2))
        order_factors = [2,3,M]
    elif c['family'] == 'square_shift':
        r = c['shift']
        check(t >= 1 and r >= 0)
        k = 6*t << r
        N = k*k*M-1
        F = (N+1) & -(N+1)
        check((F-1)**2 > N)
        order_factors = [2]
    elif c['family'] == 'riesel':
        N = (M<<t)-1
        check(t>=1)
        order_factors = [2,M]
    else:
        raise ArithmeticError("unknown family")
    z = alpha(N, D, a)
    check(power(z, N+1, N, D)==(1,0),'full-order identity failed')
    check(all(proper_order(N,D,z,ell) for ell in order_factors),'order divisor test failed')
    if 'decimal' in c:
        check(int(c['decimal']) == N)
    return N


def main():
    base = Path(__file__).resolve().parent
    src = Path(sys.argv[1]) if len(sys.argv)>1 else base/'square_certificates.json'
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    certs = json.loads(src.read_text())
    M = {h:verify_mersenne(h) for h in sorted({c['h'] for c in certs})}
    for c in certs:
        N = verify_certificate(c,M[c['h']])
        lbl={'square':'k','riesel':'j','square_power':'r (k=6·2^r)','square_shift':'b (k=6b·2^shift)'}[c['family']]
        digits=str(N)
        print(f"PROVED prime: h={c['h']}, {lbl}={c['parameter']}, D={c['D']}, a={c['a']}, {len(digits)} digits")
        if c['family']=='square_shift':print(f"shift={c['shift']}")
        if len(digits)<=1000:
            print(digits)
        else:
            from hashlib import sha256
            print(f"first/last twenty digits {digits[:20]} ... {digits[-20:]}")
            print(f"decimal SHA-256 {sha256(digits.encode('ascii')).hexdigest()}")
    print("All primality certificates verified.")


if __name__ == '__main__':
    main()
