"""Exact next Fibonacci primes at the F65 and F274 counterexamples."""
from math import gcd, isqrt, prod
F=[0,1]
for _ in range(2,360):F.append(F[-1]+F[-2])

def small_prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

def verify(j,k,b,R,facts):
    P=F[k]
    assert R==prod(p**e for p,e in facts.items()) and all(map(small_prime,facts))
    for i in range(j,k):
        d=next((p for p in range(3,i) if i%p==0),None)
        if d is not None:assert 1<F[d]<F[i] and F[i]%F[d]==0
        else:assert pow(2,F[i]-1,F[i])!=1
    assert (P-1)%R==0 and pow(b,P-1,P)==1
    assert all(gcd(pow(b,(P-1)//p,P)-1,P)==1 for p in facts)
    # Every prime q|P has multiplicative order of b divisible by R, and q=1 mod R.
    assert P<(2*R+1)**2 and gcd(P,R+1)==1
    print('Next prime index:',k,'Fibonacci prime:',P)

verify(48,83,3,F[42],{2:3,13:1,29:1,211:1,421:1})
verify(140,359,14,F[180],{2:4,3:3,5:1,11:1,17:1,19:1,31:1,41:1,61:1,107:1,181:1,541:1,2521:1,109441:1,10783342081:1})
