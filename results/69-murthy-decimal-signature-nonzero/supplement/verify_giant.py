"""Exact compressed certificate for a 4096-digit A086558 witness."""
from pathlib import Path
import json
z=json.loads(Path(__file__).with_name('giant_example.json').read_text())
n,s,k,a=z['n'],z['s'],int(z['k']),z['a']
assert n==2**12
assert k%2 and 0<k<2**s
q=k*2**s+1
# Proth's criterion: for every prime divisor r of q the order
# of a modulo r has a factor 2**s and consequently r>sqrt(q).
assert pow(a,(q-1)//2,q)==q-1
N=q**12
D=10**(n-len(str(n)))
assert n*D<=N<(n+1)*D
assert 10**(n-1)<=N<10**n
print('4096-digit certified witness (k*2^567+1)^12, prefix 4096, signature [12].')
