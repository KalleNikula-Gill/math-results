"""Exact cyclotomic zero list and CRT obstruction for the 90-cell mask."""
from collections import Counter
from functools import lru_cache
from math import gcd
from rational_certificate import E

D=max(E)
primes=[]
for n in range(2,D+2):
    if all(n%p for p in primes if p*p<=n): primes.append(n)
candidates={}
def list_orders(start, n, phi, mu):
    candidates[n]=(phi,mu)
    for i in range(start,len(primes)):
        p=primes[i]
        if (p-1)*phi>D: break
        m,f,a=n*p,phi*(p-1),1
        while f<=D:
            list_orders(i+1,m,f,-mu if a==1 else 0)
            m*=p; f*=p; a+=1
list_orders(0,1,1,1)
dist=Counter(abs(x-y) for x in E for y in E)
zeros=[]
for n,(phi,_) in sorted(candidates.items()):
    def ram(k):
        f,mu=candidates[n//gcd(k,n)]
        return mu*(phi//f)
    norm=sum(mult*ram(k) for k,mult in dist.items())
    assert norm>=0
    if norm==0: zeros.append(n)
print(len(candidates), 'orders of totient at most',D)
print('All cyclotomic zeros:',zeros)
expected=[3,10,30,36,45,54,90,100,180,270,300,675,900,1350,2700]
assert zeros==expected and all(2700%d==0 for d in zeros)
import sympy as sp
X=sp.Symbol('X')
F=sp.Poly.from_dict({(e,):1 for e in E},X)
FR=sp.Poly.from_dict({(D-e,):1 for e in E},X)
G=sp.gcd(F,FR)
assert G.degree()==sum(candidates[d][0] for d in zeros)==2012
# For a real polynomial, any unit-circle root is also a reciprocal common
# root. The cyclotomic factors already account for the full gcd degree.
print('All unit-circle zeros are 2700th roots; exact reciprocal gcd degree 2012.')
