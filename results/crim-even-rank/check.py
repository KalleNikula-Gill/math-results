"""Independent validation: compare the proof's formula with raw partition moves."""
from functools import cache
from sys import argv

def conjugate(p):
    return tuple(sum(x >= y for x in p) for y in range(1, (p[0] if p else 0)+1))

@cache
def lose(p):
    q = conjugate(p)
    return not any(lose(p[:i]+p[i+1:]) for i in range(len(p))) and not any(
        lose(conjugate(q[:i]+q[i+1:])) for i in range(len(q))
    )

def proposed(p):
    if not p:
        return True
    if (len(p)+p[0])%2:
        return False
    k = len(set(p))
    blocks = []
    prev = 0
    for x in reversed(p):
        if x == prev:
            a,b = blocks[-1]
            blocks[-1] = a,b+1
        else:
            blocks.append((x-prev, 1))
            prev = x
    assert len(blocks) == k
    l = r = 0
    for a,b in blocks:
        if a != 1 or b % 2 == 0:
            break
        l += 1
    for a,b in reversed(blocks):
        if b != 1 or a % 2 == 0:
            break
        r += 1
    return min(k,l+r)%2 == 0

def positions(rows, cols):
    if rows == 1:
        yield (cols,)
    else:
        for s in range(1,cols+1):
            for p in positions(rows-1, s):
                yield (cols,)+p

total = 1
for n in range(2, int(argv[1])+1):
    for r in range(1,n):
        for p in positions(r,n-r):
            assert lose(p) == proposed(p), p
            total += 1
print(f"Verified {total:,} partitions including empty, rows+columns ≤ {argv[1]}.")
