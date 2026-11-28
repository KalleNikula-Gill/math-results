"""Exact integer checks of the cyclic data in counterexample.md.

Run with Python 3, without any dependencies.
"""
from itertools import product

N = 900
G = list(product(range(4), range(9), range(25)))
A1 = list(product((0, 1), (0, 1, 2), (0, 5, 10, 15, 20)))
A2 = list(product((0, 2), (0, 3, 6), (0, 1, 2, 3, 4)))

# 240 times the weight, indexed by truncated valuations of CRT coordinates.
W = {
    (0, 0, 0): 10,
    (0, 1, 0): 8,
    (0, 1, 1): 12,
    (0, 1, 2): 12,
    (0, 2, 0): 8,
    (1, 0, 0): 10,
    (1, 1, 1): 45,
    (1, 2, 1): 60,
    (2, 0, 0): 10,
    (2, 1, 1): 45,
    (2, 2, 2): 240,
}

# 240 times the nonconstant coefficients of 30w, in the Ramanujan basis.
ALPHA = {
    (0, 1, 1): 60,
    (0, 2, 2): 9,
    (1, 0, 1): 40,
    (1, 1, 1): 40,
    (1, 2, 0): 8,
    (1, 2, 1): 8,
    (1, 2, 2): 9,
    (2, 0, 2): 10,
    (2, 1, 2): 10,
    (2, 2, 2): 10,
}

def valuation(p, x):
    return 2 if x % (p*p) == 0 else 1 if x % p == 0 else 0

def weight(x):
    return W.get(tuple(valuation(p, y) for p, y in zip((2, 3, 5), x)), 0)

def diff(x, y):
    return tuple((a-b)%m for a,b,m in zip(x,y,(4,9,25)))

def ramanujan(p,i,h):
    if i == 0:
        return 1
    if h >= i:
        return (p-1)*p**(i-1)
    if h == i-1:
        return -p**(i-1)
    return 0

def main():
    assert len(G)==N and len(set(A1))==len(set(A2))==30
    assert weight((0,0,0))==240
    for x in G:
        assert 0<=weight(x)<=240
        for A in (A1,A2):
            assert sum(weight(diff(x,a)) for a in A)==240

    # Independently verify the table via the analytical Fourier expansion.
    for i in ALPHA:
        assert i[0]==1 or i[1]==1 or i[2]==2
        assert i[0]==2 or i[1]==2 or i[2]==1
    for h in product(range(3),repeat=3):
        v=240
        for i,a in ALPHA.items():
            for p,b,c in zip((2,3,5),i,h):
                a*=ramanujan(p,b,c)
            v+=a
        assert v==30*W.get(h,0)

    # An ordinary complement would simultaneously have zero characters
    # at orders 2 and 4 in the first CRT coordinate, forcing cardinality
    # divisible by 4; cardinality is N/30 = 30.
    assert sum((-1)**x for x,y,z in A2)==30
    assert sum((1,0,-1,0)[x] for x,y,z in A1)==15
    assert sum((0,1,0,-1)[x] for x,y,z in A1)==15
    assert N//30==30 and (N//30)%4!=0
    print("Verified: 1800 exact convolution equations, all 27 valuation cells, and cyclic contradiction.")

if __name__=='__main__':
    main()
