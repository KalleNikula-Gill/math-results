from math import gcd,isqrt
R=(53,213,293,373)
norm=lambda m:{(x*x+2*y*y)%m for x in range(m) for y in range(m)}
print("norm residues mod16",sorted(norm(16)))
for a in R:
    assert gcd(a,400)==1
    assert all((a**3-3*2**e)%16 not in norm(16) for e in (0,1,3,4))
    assert (a**3-12)%25 not in norm(25)
    assert (a**3-12)%5==0
print("all exponent classes checked for all four residues")
q=(1<<127)-1; t=4
assert all(127%d for d in range(2,isqrt(127)+1))
for _ in range(125): t=(t*t-2)%q
assert t==0
for k in (2476,35676):
    p=k*q+1
    assert q*q>p and pow(2,p-1,p)==1 and gcd(pow(2,k,p)-1,p)==1
    assert p%400==53
    print("certified prime",p,"cube",p**3)
