"""Exact independent padded-staircase values via raw row and column deletions."""
from functools import cache
from sys import argv


def conjugate(p):
    return tuple(sum(x >= j for x in p) for j in range(1, (p[0] if p else 0)+1))


def moves(p):
    q = conjugate(p)
    return {p[:i]+p[i+1:] for i in range(len(p))} | {
        conjugate(q[:i]+q[i+1:]) for i in range(len(q))
    }


@cache
def g(p):
    vals = {g(q) for q in moves(p)}
    return next(x for x in range(len(vals)+1) if x not in vals)


def target(n):
    if n in (1, 3):
        return 2
    if n == 5:
        return 5
    if n >= 6 and n % 2 == 0:
        return 1
    return 3


for n in range(1, int(argv[1])+1 if len(argv)>1 else 8):
    p = (n,) + tuple(range(n, 0, -1))
    children = sorted({g(q) for q in moves(p)})
    print(f"n={n}: option values {children}; mex {g(p)}")
    assert g(p) == target(n)
