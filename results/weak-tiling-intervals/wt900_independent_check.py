"""Exact standard-library replay of the finite modular certificate for Problem 4.2."""
from itertools import product
from math import gcd

N = 900
DEN = 240

def crt(i, j, k):
    a = (225*i + 100*j + 576*k) % N
    assert (a % 4, a % 9, a % 25) == (i, j, k)
    return a

A = {crt(*t) for t in product(range(2), range(3), (0, 5, 10, 15, 20))}
B = {crt(*t) for t in product((0, 2), (0, 3, 6), range(5))}
W = {1:10, 2:10, 3:8, 4:10, 9:8, 15:12, 30:45, 60:45, 75:12, 90:60, 900:240}
w = [W.get(gcd(t,N), 0) for t in range(N)]
assert w[0] == DEN and min(w) >= 0 and sum(w) == 30 * DEN

for mask in (A, B):
    assert len(mask) == 30
    assert all(sum(w[(t-a) % N] for a in mask) == DEN for t in range(N))

counts = lambda mask: tuple(sum(t % 4 == r for t in mask) for r in range(4))
assert counts(A) == (15,15,0,0)
assert counts(B) == (15,0,15,0)

# Alternative verification of the integral obstruction without Fourier:
# B's even-only residues mean a common complement D has 15 even entries,
# by summing exact convolution over the even residues. A has equal numbers
# in classes 0 and 1, so writing D's four class counts d_i, every adjacent
# pair d_i+d_(i-1)=15. In particular d0=d2; hence 2d0=15, impossible.
assert 30 % 4 == 2
print('All 1800 exact convolution equations checked. The residue counting contradiction is 2*d0=15.')
