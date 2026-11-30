"""Independent standard-library verification of all finite arithmetic in FULL-PROOF.md."""
from math import gcd, isqrt
from fractions import Fraction

def square(a):
    return a>=0 and isqrt(a)**2==a

def pairs(K):
    return [(a,K//a) for a in range(1,isqrt(K)+1)
            if K%a==0 and square(K//a-a)]

expected={
    1:[(1,1)],
    2:[(1,2)],
    3:[],
    225:[(9,25),(15,15)],
    36:[(2,18),(3,12),(6,6)],
    360000:[(200,1800),(300,1200),(576,625),(600,600)],
}
for K,P in expected.items():
    assert pairs(K)==P
    print("K",K,"pairs a<=b",P,"ordered",sum(1 if a==b else 2 for a,b in P))

def E_count(b,p):
    return 1+sum((y*y-x**3-b*x)%p==0 for x in range(p) for y in range(p))

assert (E_count(8,3),E_count(8,5))==(4,10)
assert (E_count(144,5),E_count(144,11))==(8,12)
assert gcd(4,10)==2 and gcd(8,12)==4
assert not square(12*(12**2+144))
assert 3**2==1**3+8 and 45**2==9**3+144*9
assert Fraction((9**2-144)**2,4*9*(9**2+144))==Fraction(49,100)
assert 36*10**4==360000
assert { (2*u**4+72*v**4)%16 for u,v in ((1,1),(0,1),(1,0)) }=={2,8,10}
for A,B in ((1,16),(1,4)):
    assert all((A*u**4+B*v**4)%3!=0 for u,v in ((1,1),(0,1),(1,0)))
print("Rank and torsion residue computations, duplication, and baselines verified.")
assert {b-a for a,b in pairs(360000) if a<b}=={100*9,100*16,49}
assert Fraction(144,9)==16
