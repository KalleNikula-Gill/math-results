"""Exact supplementary replay; PROOF.md proves both universal statements."""
from math import isqrt
from random import Random

def phi(n):
    nn, v = n, n
    i = 2
    while i*i <= nn:
        if nn % i == 0:
            v = v // i * (i-1)
            while nn % i == 0:
                nn //= i
        i += 1 if i == 2 else 2
    if nn > 1:
        v = v // nn * (nn-1)
    return v

def check_modulus(m):
    t = 5*phi(m)
    a = t-5
    assert a >= 0
    assert (32*pow(2,a,m)+243*pow(3,a,m)-7776*pow(6,a,m)-1)%m == 0
    assert (pow(2,t,m)-1)*(pow(3,t,m)-1)%m == 0

assert (2**5,3**5,6**5)==(32,243,7776)
for m in range(2,20001):
    check_modulus(m)
rng=Random(849860)
for _ in range(128):
    check_modulus(rng.randint(2,2**40))
for h in range(5,401):
    o3=2*3**(h-1); M3=3**h
    assert pow(2,o3,M3)==1 and pow(2,o3//2,M3)!=1 and pow(2,o3//3,M3)!=1
    o2=2**(h-2); M2=2**h
    assert pow(3,o2,M2)==1 and pow(3,o2//2,M2)!=1
    assert o3>3*h and o2>h
for z in range(5,201):
    right=6**z+1
    yd={3**y for y in range(5,3*z+1)}
    assert not any(right-2**x in yd for x in range(5,3*z))
print("All moduli 2..20000, 128 exact sampled moduli, 396 local orders and bounded global scan passed.")
