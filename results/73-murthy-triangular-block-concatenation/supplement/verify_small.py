"""Verify the 24 explicit exceptional rows in proof.md."""
changes = {
    2: (None, (2, 3)),
    4: (8, None),
    6: (None, (16, 21)),
    7: (None, (22, 24)),
    10: (None, (50, 55)),
    12: (None, (68, 78)),
    13: (None, (80, 81)),
    14: (92, (93, 94)),
    17: (None, (138, 140)),
    18: (None, (154, 171)),
    19: (None, (172, 186)),
    20: (None, (200, 210)),
    21: (None, (211, 216)),
    22: (None, (242, 253)),
    141: (None, (9871, 9875)),
}

for n in (*range(1, 23), 45, 141):
    first = n*(n-1)//2+1
    perm = list(range(first, first+n))
    last, swap = changes.get(n, (None,None))
    if last is not None:
        perm.remove(last)
        perm.append(last)
    if swap is not None:
        i, j = map(perm.index, swap)
        perm[i], perm[j] = perm[j], perm[i]
    assert sorted(perm) == list(range(first, first+n))
    r = 0
    for x in perm:
        r = (r*10**len(str(x))+x) % n
    assert r == 0, n
print("PASS all 24 explicit small or mixed-width rows.")
