"""Verify the 61-digit compact example without any primality library."""
from math import gcd,isqrt
from pathlib import Path
pvals=[];proven=set()
for line in Path('safe_prime_example.log').read_text().splitlines():
    a=line.split()
    if a[0]=='BASE':
        p=int(a[1]); assert p>1 and all(p%j for j in range(2,isqrt(p)+1))
    elif a[0]=='POCK':
        p,r,b=map(int,a[1:4])
        assert r in proven and (p-1)%r==0 and r*r>p
        assert pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//r,p)-1,p)==1
    else:
        assert a[0]=='GEOMETRIC'
        h,A,B,C,D,u,v=map(int,a[2:]);break
    proven.add(p);pvals.append(p)
r,p=pvals[-2:]
assert p==2*r+1 and len(str(p))==61
assert 1<h<p and pow(h,r,p)==1 and pow(h,1,p)!=1
assert pow(1+h,r,p)==p-1
assert len({A,B,C,D})==4 and all(pow(x,r,p)==1 for x in (A,B,C,D))
assert B==h*A%p and D==h*C%p and (A+B)%p==p-1
assert u==(A+C)%p and v==(B+D)%p
assert all(1<x<p-1 and pow(x,r,p)==p-1 for x in (u,v))
print('61-digit safe prime and compact Hamiltonian repair verified exactly')
A=pow(3,-1,p);C=pow(4,5,p)*A%p;D=pow(4,11,p)*A%p
assert 11<r and len({A,C,D})==3 and pow(-3,r,p)==p-1
assert (A-4*A)%p==p-1
X=[(A-4*C)%p,(C-4*D)%p,(D-4*A)%p]
assert X==[p-1365,p-5592064,1398100]
assert all(0<x<p-1 and pow(x,r,p)==p-1 for x in X)
print('Compact directed difference repair at the same 61-digit prime verified exactly')
