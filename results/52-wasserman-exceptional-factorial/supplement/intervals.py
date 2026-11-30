"""Optional small interval proof for the finite exclusion range 53..9999."""
from functools import lru_cache
from verify import factorial_counts,primes,factors
from bisect import bisect_right

@lru_cache(None)
def data(n):
    Q=factorial_counts(n)
    m=[0]
    for e in Q.values():m.append(m[-1]+e)
    return Q,m

def excl(a,b,details=False):
    A,H=data(a);B,J=data(b)
    U=primes[J[-1]-1];R=H[-1]
    L=U.bit_length()-1
    worst=None
    ct=0
    for x in range(4,L*L+1):
        fs=factors[x];q=fs[0][0]
        if q==x or x//q>L:continue
        if any(B.get(p,0)<e for p,e in fs):continue
        i=R-H[bisect_right(primes,x,0,len(A))]
        v=primes[i]**(x//q)
        if v<=U:return False
        ct+=1
        if worst is None or v<worst[0]:worst=(v,x,i+1,primes[i])
    return (U,L,ct,worst) if details else True

lo=53
while lo<=9999:
    assert excl(lo,lo)
    left,right=lo,10000
    while left+1<right:
        m=(left+right)//2
        if excl(lo,m):left=m
        else:right=m
    print(lo,left,excl(lo,left,True))
    lo=left+1
