"""Independent Pocklington check for Song's counterexample (stdlib only)."""
from math import gcd, isqrt
u, v = 349, 211
P = 2**346 * 3**210 + 1
p = 2*P - 1
known_p = int("4496472964633585953573929330585936922663991284080647390206409356173517030491544235577839742463186831202656168726848043045361730726878175875806883169641476374412343013803676006037352962524703526459457667073")
assert p == known_p
for q in (u,v):
    assert q>1 and all(q%d for d in range(2,isqrt(q)+1))
for n,e in [(P,346),(p,347)]:
    assert n-1 == 2**e * 3**210
    base = min(a for a in range(2,1000) if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in (2,3)))
    assert base == 7
    for q in (2,3):
        b=pow(base,(n-1)//q,n)
        assert pow(b,q,n)==1 and gcd(b-1,n)==1
    print(f"{len(str(n))} digits: {n}; smooth-minus-one primality certificate checked using base {base}")
assert p*p-1 == 2**348 * 3**210 * P
N=(348+1)*(210+1)*2
assert N==2*u*v==147278>518
print(f"tau(p^2-1)={N}=2*{v}*{u}")
