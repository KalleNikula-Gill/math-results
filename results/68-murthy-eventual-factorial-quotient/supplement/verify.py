#!/usr/bin/env python3
"""Independent integer replay for A096123's infinite counterexample family.

This has no external dependencies and does not materialize any factorial.
"""
from hashlib import sha256
import sys


def check(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def factorial_v(n, p):
    value = 0
    while n:
        n //= p
        value += n
    return value


def family(H):
    check(H >= 4 and H % 2 == 0)
    M = 1 << H
    n = 2 * M - 4
    x = 1 << (H // 2)
    check(n // 2 == M - 2 and n % 2 == 0)
    check((M - 2) // 2 * 2 == M - 2 and (M - 2) // 2 > 1)
    check(M - 1 == (x - 1) * (x + 1) and x - 1 > 1)
    check(M % 2 == 0 and M // 2 > 1)
    have = factorial_v(n, 2)
    want = 2 * factorial_v(M, 2)
    check(have == 2 * M - H - 3 and want == 2 * M - 2)
    check(want - have == H + 1)
    return n, M


def exact_primary(H):
    check(H >= 4 and H % 2 == 0)
    M = 1 << H
    n = 2 * M - 2
    T = M - 1
    x = 1 << (H // 2)
    check(n == 2 * T)
    check(T == (x - 1) * (x + 1) and x - 1 > 1)
    check(M % 2 == 0 and M // 2 > 1)
    have = n - n.bit_count()
    want = 2 * (M - M.bit_count())
    check(have == 2 * M - 2 - H and want == 2 * M - 2)
    check(want - have == H)
    return n, T


def lucas_lehmer_suffices(h):
    check(h >= 3 and h % 2 == 1)
    p = (1 << h) - 1
    residue = 4
    for _ in range(h - 2):
        residue = (residue * residue - 2) % p
    check(residue == 0)
    return p


def exact_t_from_mersenne(h):
    p = lucas_lehmer_suffices(h)
    n, M = family(2 * h)
    T = M - 1
    check(T == p * (p + 2))
    check(factorial_v(n, p) - 2 * factorial_v(T, p) == -1)
    return n, M - 2


def factor_small(n):
    f = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            f.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return f + ([n] if n > 1 else [])


def main():
    for H in range(4, 300, 2):
        n, T = exact_primary(H)
        check(factorial_v(n, 2) == n - n.bit_count())
        check(factorial_v(n, 2) < 2 * factorial_v(T + 1, 2))
        family(H)
    n, T = exact_primary(3321926)
    check(10**999999 <= n < 10**1000000)
    print("Main family: n=2^3321927-2 has exactly 1,000,000 decimal digits.")
    print("Exact t(n)=2^3321926-1; 2-adic deficit at t(n)+1 is 3,321,926.")
    print("Family identity replayed for every even H in [4,298].")
    n, M = family(1002)
    print(f"At H=1002: n has {len(str(n))} digits; forced deficit 1003.")
    print(f"n={n}")
    n, M = family(22)
    T = M - 1
    factors = factor_small(T)
    check(factors == [3, 23, 89, 683])
    for p in [2] + factors:
        check(factorial_v(n, p) >= 2 * factorial_v(T, p))
    print(f"At H=22, equality with upper bound: t({n})={T}.")
    h = int(sys.argv[1]) if len(sys.argv) > 1 else 1279
    n, T = exact_t_from_mersenne(h)
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print(f"At H={2*h}, exact t(n)=n/2: n has {len(str(n))} digits.")
    print(f"Decimal n SHA-256: {sha256(str(n).encode('ascii')).hexdigest()}")
    if len(str(n)) <= 1000:
        print(f"n={n}")
        print(f"t(n)={T}")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
