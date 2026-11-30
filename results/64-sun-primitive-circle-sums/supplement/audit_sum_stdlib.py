"""Check finite coverage, exact constants, and independent explicit small cycles."""
from pathlib import Path
from fractions import Fraction
from math import prod, isqrt
from hashlib import sha256
def isprime(v):
    return v>1 and all(v%d for d in range(2,isqrt(v)+1))
def primerange(a,b):
    return (v for v in range(a,b) if isprime(v))
def factorint(v):
    return [d for d in range(2,v+1) if v%d==0 and isprime(d)]
import sys
s={};small=set()
for row in Path("cycles_500.log").read_text().splitlines():
    if not row or not row[0].isdigit():continue
    p,k,ans,nodes,key,seq=row.split()
    p=int(p); cycle=list(map(int,seq.split(',')))
    assert ans=='yes' and key=='cycle' and isprime(p)
    assert len(cycle)==len(set(cycle))==(p-1)//2
    assert all(0<x<p and pow(x,(p-1)//2,p)==1 for x in cycle)
    divs=[(p-1)//r for r in factorint(p-1)]
    for a,b in zip(cycle,cycle[1:]+cycle[:1]):
        t=(a+b if k=='sum' else a-b)%p
        assert t and all(pow(t,d,p)!=1 for d in divs)
    if k=='sum':
        assert p not in small; small.add(p)
assert small==set(primerange(23,501))
hard={int(line.split()[0]) for line in Path("undirected_hard_50m.tsv").read_text().splitlines()}
big={p for p in hard if p>500}; assert hard-big <= small
for i in range(4):
    lines=Path(f"sum_cert_{i}_of_4.log").read_text().splitlines()
    assert lines[-1]==f'DONE {i}/4 processed {len(lines)-1} failed 0'
    for row in lines[:-1]:
        p,k,h=row.split();p=int(p);h=int(h)
        assert p in big and k=='sum' and 0<h<2**64 and p not in s
        s[p]=h
assert set(s)==big
print('Exact explicit small sum cycles:',len(small))
print('Finite sieve exceptions through 50,000,000:',len(hard))
print('Sieve exceptions >500, all exact verified cycles:',len(big))
print('Largest exception:',max(hard))
print('SHA-256 checksums of large deterministic cycle digests: ',sha256(''.join(f'{p} {s[p]}\n' for p in sorted(s)).encode()).hexdigest())
R=list(primerange(2,24))
P=prod(R[0:8]);D=prod(r-1 for r in R[0:8])
assert (Fraction(9,2)*2**8*P/D)**2<50000000
P=prod(R[0:9]);D=prod(r-1 for r in R[0:9])
assert (Fraction(9,2)*2**9*P/D)**2<P
print('Threshold primorial integer constants verified')
