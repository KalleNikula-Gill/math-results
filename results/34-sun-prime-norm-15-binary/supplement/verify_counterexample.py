"""Standard-library replay of SPN15, exact numeric counterexample."""
from functools import lru_cache
from json import load
from math import gcd,prod
from pathlib import Path
from sys import argv
C=load(open(argv[1] if len(argv)>1 else Path(__file__).with_name('SECOND-CERTIFICATE.json')))
P=C['P']
@lru_cache(maxsize=None)
def prime(q):
    if q==2:return True
    assert q>2 and q&1
    node=C['primality'][str(q)]
    a,F=node['a'],node['factorization']
    assert 1<a<q and len(F)==len({p for p,e in F})
    assert all(1<p<q and e>0 for p,e in F)
    assert prod(p**e for p,e in F)==q-1
    assert all(prime(p) for p,e in F)
    assert pow(a,q-1,q)==1
    assert all(gcd(pow(a,(q-1)//p,q)-1,q)==1 for p,e in F)
    return True
assert prime(P) and P>7 and P%12==7
L=0
while 15*(1<<L)<P:L+=1
assert 15*(1<<(L-1))<P<15*(1<<L)
obs=C['obstructions']
assert [e for e,q,v in obs]==list(range(L))
for e,q,v in obs:
    assert prime(q) and q%3==2 and v>0 and v%2==1
    d=P-15*(1<<e)
    assert d%q**v==0 and d%q**(v+1)!=0
print('Verified prime:',P)
print('Verified all',L,'exponents',f'0..{L-1}', 'using exact odd valuations.')
print('First excluded by size:',15*(1<<L))
