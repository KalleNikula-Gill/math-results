"""Independent frequency implementation and exact checks for the closed formula."""
from collections import Counter
from itertools import product

def step(ls):
    cs=Counter(ls)
    return tuple(cs[i] for i in range(max(ls)+1))

def transient(ls):
    seen={}
    while ls not in seen:
        seen[ls]=len(seen)
        ls=step(ls)
    return seen[ls]

def formula(a,b):
    m=max(a,b)
    return (2*m-3) + ({3:4,4:2,5:4}.get(m,0) if a==b else 0)

cycle=((2,2),(0,0,2),(2,0,1),(1,1,1),(0,3),(1,0,0,1))
assert tuple(map(step,cycle))==cycle[1:]+cycle[:1]
for n in range(10,10001):
    ls=tuple(map(int,bin(n)[2:]))
    assert transient(ls)==formula(*step(ls))
for a,b in product(range(81),range(1,81)):
    if a+b>=4:
        assert 1+transient((a,b))==formula(a,b)
print('Verified six-cycle, n=10..10000 and all valid count pairs with zero/one counts up to 80.')
