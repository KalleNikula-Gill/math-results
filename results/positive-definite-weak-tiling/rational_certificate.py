"""Exact positive-definite common cover and all 2-power obstructions."""
from itertools import product
from collections import Counter
from math import gcd

def crt(z):
    return sum(x * y for x, y in zip(z, (225, 100, 576))) % 900

A = set(map(crt, product(range(2), range(3), range(0, 25, 5))))
B = set(map(crt, product(range(0, 4, 2), range(0, 9, 3), range(5))))
E = {3 * x + r for r, S in enumerate((A, A, B)) for x in S}
assert len(A) == len(B) == 30 and len(E) == 90 and max(E) == 2630
scaled = {1:10, 2:10, 3:8, 4:10, 9:8, 15:12, 30:45, 60:45, 75:12, 90:60, 900:240}
def value(n):
    return scaled.get(gcd(n, 900), 0) if n is not None else 0
W = [value(n // 3 if n % 3 == 0 else None) for n in range(2700)]
assert W[0] == 240
assert all(sum(W[(n-e) % 2700] for e in E) == 240 for n in range(2700))

indices = [0] * 8 + [1] + [0] * 3
targets = [30, 30, -7, -1, 1, 3, 2, 1, 1, 1, 1, 1]
for j, (i, target) in enumerate(zip(indices, targets), 1):
    n = 2 ** j
    counts = Counter(e % n for e in E)
    assert counts[i] - counts[i + n // 2] == target != 0
assert max(E) < 2 ** 12
print('Verified 2700 anchored convolution equations and every primitive 2-power obstruction.')

# Exact, independent Fourier evaluation of the gcd weights using the
# integer Ramanujan formula c_m(k)=sum_{d | gcd(m,k)} d*mu(m/d).
def divisors(n):
    return [d for d in range(1,n+1) if n % d == 0]
def mobius(n):
    if n == 1:
        return 1
    return -sum(mobius(d) for d in divisors(n) if d != n)
def ramanujan(m,k):
    return sum(d * mobius(m // d) for d in divisors(gcd(m,k)))
fourier = [sum(weight * ramanujan(900 // d,k)
               for d,weight in scaled.items()) for k in divisors(900)]
assert min(fourier) == 0 and max(fourier) == 7200
print('Verified exact nonnegative Fourier coefficients on all 27 gcd classes.')
