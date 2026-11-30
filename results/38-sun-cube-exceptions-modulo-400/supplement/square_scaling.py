from math import isqrt
M=5884015571
inert=[277,5,13,23,91583,5,23869,53,43319,5,229309,797,47,5,13,71,2649397,51239,112621,19853,37,5,18661,60029,233183,5,13,6053,1117,5,15287,1061,853,5,1213,47,23,57269,13,2828803631,1093,5,181,169389023,61,5,36781,23,109,5,13,389,311,5,373,317591,37,701,23,53,8293,5,13,8204087]
def check(n,p):
    assert p%8 in (5,7) and all(p%d for d in range(2,isqrt(p)+1))
    assert n%p==0 and n%(p*p)!=0
assert len(inert)==64 and M*M<3*2**64 and M*M>=3*2**63
for e,p in enumerate(inert):check(M*M-3*2**e,p)
check(4*M*M-3,2749)
print("Sun seed replayed at all 64 exponents. The 2749 test permits arbitrary doubling.")
print("Square of 2^100 times the seed:",(2**100*M)**2)
