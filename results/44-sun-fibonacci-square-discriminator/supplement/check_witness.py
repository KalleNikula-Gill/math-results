"""Exact certificate for Sun's Fibonacci square-discriminator counterexamples."""
from math import isqrt

def execute(m):
    f=[0,1]
    while len(f)<=m:
        f.append(f[-1]+f[-2])
    M=f[m]
    n=isqrt(M-1)
    assert n>17 and n*n<M and M<(n+1)**2
    t=max(i for i in range(m) if f[i]<=2*n-1)
    assert f[t]<=2*n-1<f[t+1]
    fermat=proper=0
    for i in range(t+1,m+1):
        d=next((j for j in range(2,isqrt(i)+1) if i%j==0),None)
        if d is not None:
            if d==2:d=i//2
            assert 1<f[d]<f[i] and f[i]%f[d]==0
            proper+=1
        else:
            assert f[i]>2 and pow(2,f[i]-1,f[i])!=1
            fermat+=1
    print('Index:',m,'start:',t+1,'proper-factor witnesses:',proper,'Fermat witnesses:',fermat)
    print('n =',n)
    print('M =',M)
    print()
for m in (274,2970):execute(m)

f=[0,1]
for _ in range(2,66):
    f.append(f[-1]+f[-2])
n=1485607537
M=f[65]
p=14736206161
assert 2*n-1==f[47]==2971215073
assert M==17167680177565==5*233*p
assert all(p%d for d in range(2,isqrt(p)+1)) and p>2*n
for i in range(48,66):
    d=next((j for j in range(2,isqrt(i)+1) if i%j==0),None)
    if d is None:assert pow(2,f[i]-1,f[i])!=1
    else:
        if d==2:d=i//2
        assert 1<f[d]<f[i] and f[i]%f[d]==0
print('Compact exact witness:',n,M,'prime factor',p)
