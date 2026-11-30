from collections import deque
from itertools import product
half = {tuple(map(int, s)) for s in '012 021 023 032 102 120 200 211 213 222 231 233 302 320'.split()}
zero = (0, 0, 0)
B = tuple(product((0, 1), repeat=3))
def mod(t): return tuple(x % 4 for x in t)
def cover(c): return [tuple(x-y for x, y in zip(c, b)) for b in B]
def doubled(t):
    r = mod(t)
    return 2 if r == zero else int(r in half)
adj = {u: set() for u in half}
counts = [0, 0]
for c in product(range(4), repeat=3):
    nonzero = [mod(t) for t in cover(c) if doubled(t)]
    assert sum(doubled(t) for t in nonzero) == 2, c
    counts[len(nonzero)-1] += 1
    if len(nonzero) == 2:
        u, v = nonzero
        assert u != v and u in half and v in half
        adj[u].add(v); adj[v].add(u)
assert counts == [8, 56], counts
starts = [(-4,-2,-3), (-4,-3,-2), (-5,-4,-2), (-4,-5,-2), (-3,-4,-2), (-2,-3,-3), (-3,-2,-4)]
cells = [(-4,-2,-2), (-4,-3,-2), (-4,-4,-2), (-3,-4,-2), (-2,-3,-2), (-2,-2,-3), (-3,-2,-3)]
assert len(set(starts)) == 7
assert all(doubled(u) == 1 for u in starts)
for i, c in enumerate(cells):
    assert {t for t in cover(c) if doubled(t)} == {starts[i], starts[(i+1)%7]}
tree = '012-021 012-023 012-102 012-302 021-032 021-120 021-320 102-211 102-213 102-231 102-233 211-200 211-222'.split()
for item in tree:
    u,v = [tuple(map(int, s)) for s in item.split('-')]
    assert v in adj[u], item
seen = {mod(starts[0])}
q = deque(seen)
while q:
    for v in adj[q.popleft()]:
        if v not in seen:
            seen.add(v); q.append(v)
assert seen == half
print('PASS: all 64 covering equations, a literal Z^3 7-cycle, and 14 connected residue starts.')
