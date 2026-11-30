#!/usr/bin/env python3
"""Exact checker and terminating-in-theory construction, Python standard library only.

Without arguments, checks the finite arithmetic routines. This is not a
claim of a computed counterexample. Use "verify certificate.json" for an
independent replay of a candidate or "construct --start 2 --limit 30" for
a short trial. Omitting --limit gives the provably terminating search.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import count
from math import isqrt
import json
import random
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def primes_to(maximum):
    s = bytearray(b"\x01") * (maximum + 1)
    s[:2] = b"\x00\x00"
    for p in range(2, isqrt(maximum) + 1):
        if s[p]:
            s[p*p::p] = b"\x00" * ((maximum-p*p)//p + 1)
    return (p for p in range(2, maximum + 1) if s[p])


def is_prime(q):
    return q >= 2 and all(q % p for p in range(2, isqrt(q) + 1))


def common_inert(q):
    return q > 5 and all(pow(-t, (q-1)//2, q) == q-1 for t in (2, 5))


def shifts(L):
    return {
        (1 << j) + c*(1 << e) if side == 0 else c*(1 << j) + (1 << e)
        for j in range(3) for c in (3, 5) for side in (0, 1)
        for e in range(L+1)
    }


def greedy_residue(targets, q):
    """Maximize # distinct targets with q||r-target. Ties go to least r."""
    hist = defaultdict(Counter)
    q2 = q*q
    for s in targets:
        r = s % q2
        hist[r % q][r] += 1
    best = (-1, 0)
    for r0, counts in hist.items():
        if len(counts) < q:
            r = r0
            while r in counts:
                r += q
        else:
            r = min(counts, key=lambda r: (counts[r], r))
        best = max(best, (sum(counts.values())-counts[r], -r))
    if best[0] < 1:
        return 0
    return -best[1]


def covered(target, residue, q):
    return (residue-target) % q == 0 and (residue-target) % (q*q) != 0


def crt_step(r, mod, s, q2):
    return r + mod * ((s-r)*pow(mod, -1, q2) % q2), mod*q2


def verify(cert):
    n, L, rows = int(cert["n"]), int(cert["L"]), cert["congruences"]
    if n < 4 or n % 8 != 7 or L < 0 or n.bit_length() > L:
        raise ValueError("Invalid target, modulo 8 class, or exponent cutoff")
    residual = shifts(L)
    seen = set()
    for q, s in rows:
        q, s = int(q), int(s)
        if not is_prime(q) or not common_inert(q) or q in seen:
            raise ValueError(f"Invalid inert prime {q}")
        if not 0 <= s < q*q or (n-s) % (q*q):
            raise ValueError(f"Failed congruence for {q}")
        seen.add(q)
        residual = {shift for shift in residual if not covered(shift, s, q)}
    if residual:
        raise ValueError(f"{len(residual)} shifts not certified")
    return len(seen), n.bit_length()


def construct(x):
    L = 10*x
    remaining = shifts(L)
    rows = []
    r, mod = 7, 8
    primes = [p for p in primes_to(2*x) if common_inert(p)]
    for q in primes:
        if q > x or not remaining:
            break
        residue = greedy_residue(remaining, q)
        remaining = {s for s in remaining if not covered(s, residue, q)}
        rows.append([q, residue])
        r, mod = crt_step(r, mod, residue, q*q)
    patch = [q for q in primes if q > x]
    if len(remaining) > len(patch):
        return None
    for shift, q in zip(sorted(remaining), patch):
        residue = (shift+q) % (q*q)
        rows.append([q, residue])
        r, mod = crt_step(r, mod, residue, q*q)
    n = r+mod
    if n.bit_length() > L:
        return None
    out = {"n": str(n), "L": L, "congruences": rows}
    verify(out)
    return out


def selftest():
    for t in (2, 5):
        assert 7 not in expected(t)
    rng = random.Random(302985)
    c = 0
    for q in primes_to(150):
        assert is_prime(q)
        squares = {i*i % q for i in range(q)}
        if q > 5:
            assert common_inert(q) == all(-t % q not in squares for t in (2, 5))
        if not common_inert(q):
            continue
        for _ in range(4):
            targets = {rng.randrange(q*q*2) for z in range(90)}
            r = greedy_residue(targets, q)
            base = Counter(s % q for s in targets)
            lifts = Counter(s % (q*q) for s in targets)
            exact = min(range(q*q), key=lambda z: (lifts[z]-base[z%q], z))
            assert r == exact
            cur, M = crt_step(7, 8, r, q*q)
            assert 0 <= cur < M and cur % 8 == 7 and cur % (q*q) == r
            c += 1
    for L in range(3, 20):
        src = {(1 << a)+h*(1 << b) for a in range(L+1) for b in range(L+1)
               if min(a,b) <= 2 for h in (3,5)}
        assert src == shifts(L)
    for x in (2, 3, 5, 10):
        assert construct(x) is None
    print(f"Passed local residue, inert-prime, CRT and shift tests; {c} exhaustive greedy replay fixtures.")
    print("No numerical full counterexample is claimed by this test.")


def expected(t):
    return {(a*a+t*b*b)%8 for a in range(8) for b in range(8)}


def main():
    parser = ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command")
    v = subs.add_parser("verify")
    v.add_argument("certificate")
    s = subs.add_parser("construct")
    s.add_argument("--start", type=int, default=2)
    s.add_argument("--limit", type=int)
    args = parser.parse_args()
    if args.command == "verify":
        with open(args.certificate) as stream:
            print("Entire counterexample certificate verified.", verify(json.load(stream)))
    elif args.command == "construct":
        for x in count(max(2,args.start)):
            if args.limit is not None and x > args.limit:
                print("No certified hit in this finite construction range.", file=sys.stderr)
                return 1
            cert = construct(x)
            if cert is not None:
                print(json.dumps(cert))
                return 0
    else:
        selftest()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
