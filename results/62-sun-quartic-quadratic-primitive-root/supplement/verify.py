from math import isqrt

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def eligible(p):
    Q={}
    for x in range(1,isqrt(isqrt(p-2))+1):
        for y in range(1,isqrt(p-1-x**4)+1):
            q=x**4+y*y
            if prime(y+1) and prime(q):
                Q.setdefault(q,[]).append((x,y))
    return Q

def verify(p,expected):
    assert p>5 and prime(p)
    Q=eligible(p)
    assert set(Q)==set(expected)
    for q,d in expected.items():
        assert d<p-1 and (p-1)%d==0 and pow(q,d,p)==1
        for j in range(1,d):
            assert pow(q,j,p)!=1
    print("EXACT COUNTEREXAMPLE",p,"complete eligible primes and orders",sorted(expected.items()))
    print("Representations:",Q)

verify(71,{2:35,5:5,17:10,37:7})
assert pow(17,35,71)==70
print("17 is a quadratic nonresidue, so the weaker clause is unaffected.")

# Additional direct counterexamples for the same quartic–quadratic clause.
verify(89,{2:11,5:44,17:44,37:8})
verify(151,{2:15,5:75,17:75,37:75,97:75,101:50})
verify(229,{2:76,5:114,17:19,37:57,97:114,101:76,181:114})
assert pow(37,44,89)==88
assert pow(101,75,151)==150
assert pow(2,114,229)==228

for p in range(7,71):
    if prime(p):
        assert any(next(j for j in range(1,p) if pow(q,j,p)==1)==p-1 for q in eligible(p))
print("71 is the first counterexample to the quartic–quadratic primitive-root clause.")
