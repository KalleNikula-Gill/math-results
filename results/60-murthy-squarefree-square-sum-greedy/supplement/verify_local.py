"""Finite checks of local identities in FULL-PROOF.md; not used as proof."""
from collections import Counter
from math import gcd, isqrt
from random import Random

# The squarefree residues modulo 8; for q mod 4, r and s mod 8 suffice.
sf8 = (1, 2, 3, 5, 6, 7)
count2 = 0
for x in sf8:
    for y in sf8:
        if (x % 2 and y % 4 != 2) or (not x % 2 and y % 4 != 3):
            continue
        for r in (1, 3, 5, 7):
            s = (x-y)*pow(r,-1,8) % 8
            assert s % 2
            q,k = (r+s)//2, (s-r)//2
            z = (q*q-x) % 4
            assert z and z == (k*k-y) % 4
            count2 += 1
print('modulo-8 input tuples with safe z modulo 4:', count2)

for p in (3, 5, 7, 11, 13, 17, 23, 31, 41):
    m = p*p
    units = [r for r in range(m) if r % p]
    roots = [[] for _ in range(m)]
    for q in range(m):
        roots[q*q % m].append(q)
    maxbad = 0
    for x in range(1,m):
        # Equation (r-q)^2 = y gives the implied y for each x,q,r.
        tally = Counter((r-q)**2 % m for q in roots[x] for r in units)
        tally.pop(0, None)
        maxbad = max(maxbad, max(tally.values(), default=0))
        assert max(tally.values(), default=0) <= 4
        if p <= 7:
            # Independent direct brute force via q=(r+(x-y)/r)/2.
            inverses = {r:pow(r,-1,m) for r in units}
            i2 = pow(2,-1,m)
            for y in range(1,m):
                direct = sum(((r+(x-y)*inverses[r])*i2)**2 % m == x for r in units)
                assert direct == tally[y]
    print('p=', p, 'maximum bad unit classes:', maxbad, 'of', len(units))
    if p == 3:
        assert len(units)-maxbad >= 2

def squarefree(n):
    return n > 1 and all(n % (j*j) for j in range(2,isqrt(n)+1))
def prime(n):
    return n > 1 and all(n % j for j in range(2,isqrt(n)+1))

# Synthetic squarefree parent sets check the integer constructions in (8).
Q=50000
P = [r for r in range(98*Q//100,99*Q//100+1) if prime(r)]
T = {j:[y for y in range(2,Q//1000+1) if squarefree(y) and y%4==j] for j in (2,3)}
total = 0
R=Random(76043)
for _ in range(3200):
    x=R.randrange(Q*Q,101*Q*Q//100+1)
    if x%4==0:
        continue
    cand=set()
    for r in P:
        for y in T[2 if x%2 else 3]:
            if (x-y)%r:
                continue
            s=(x-y)//r; assert s%2
            q,k=(s+r)//2,(s-r)//2
            z=q*q-x
            assert z==k*k-y and z%4 and y<=2*k-1 and 1<z<Q*Q//16
            assert q not in cand
            cand.add(q); total+=1
assert total > 20
print('exact integer constructions and q-injectivity checked:',total)
