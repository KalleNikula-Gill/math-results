"""Independent standard-library finite certificate check; no prime search assumptions."""
from math import isqrt
from pathlib import Path
import re

text = Path(__file__).with_name("finite_certificate.txt").read_text()
chains = {}
for row in text.splitlines():
    m = re.fullmatch(r"class (\d+), (\d+) prime checkpoints: ([0-9, ]+)", row)
    if m:
        a,k = int(m[1]),int(m[2])
        chain = [int(s) for s in m[3].split(",")]
        if len(chain)!=k or a in chains:
            raise ValueError("certificate length or class repetition")
        chains[a]=chain
start = {1:13,5:5,7:7,11:11}
if set(chains)!=set(start):
    raise ValueError("missing residue class")
limit=max(isqrt(chain[-1]) for chain in chains.values())
sieve=bytearray(b"\x01")*(limit+1)
sieve[0:2]=b"\x00\x00"
for j in range(2,isqrt(limit)+1):
    if sieve[j]:
        sieve[j*j::j]=b"\x00"*((limit-j*j)//j+1)
small=[j for j in range(2,limit+1) if sieve[j]]
for a,S in chains.items():
    if S[0]!=start[a] or S[-1]<8_000_000_000:
        raise ValueError("chain does not bridge the cutoff")
    for p in S:
        if p % 12 != a or any(p%r==0 for r in small if r*r<=p):
            raise AssertionError(("invalid prime",p))
    for p,q in zip(S,S[1:]):
        if not p < q <= p+12*(p//4):
            raise AssertionError(("uncovered interval",p,q))
print(f"Certified all four residue chains with {sum(map(len,chains.values()))} primes.")
