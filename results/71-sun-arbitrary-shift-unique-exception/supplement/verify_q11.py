"""Direct arithmetic witness; no search or external libraries."""
from math import gcd
q=11;a0=2
assert pow(2,10,q)==1 and pow(2,5,q)!=1 and pow(2,2,q)!=1
P={pow(2,j,q) for j in range(10) if gcd(j,10)==1}
assert P=={2,6,7,8}
products={(x-a0)%q for x in P}-{0}
assert products=={4,5,6}
N=lambda a:{b for b in range(1,q) if b!=a and (a*b)%q in products}
assert N(2)==N(9)=={3,8}
forced=[(2,3),(3,9),(9,8),(8,2)]
assert all(b in N(a) for a,b in forced)
print("q=11, a0=2, allowed products",sorted(products),"; forced proper cycle:",forced)
