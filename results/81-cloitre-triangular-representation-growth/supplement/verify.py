#!/usr/bin/env python3
from math import isqrt, prod
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def predicted(ps):
    m=prod(ps);P=prod(p+2 for p in ps)
    s=sum(pow(-2,(p-1)//2,p)==1 for p in ps)
    assert (P+3**(s+1)+2)%6==0
    t=3*(m*m-1)//8
    assert 8*t+3==3*m*m
    return m,P,s,(P+3**(s+1)+2)//6,t
def direct(m):
    N=3*m*m;c=0
    for x in range(1,isqrt(N//3)+1,2):
        for y in range(x,isqrt((N-x*x)//2)+1,2):
            j=N-x*x-y*y;z=isqrt(j)
            if z*z==j and z>=y:c+=1
    return c
for ps in ([],[5],[11],[17],[5,11],[5,17],[11,17],[5,11,17]):
    m,P,s,n,t=predicted(ps)
    assert direct(m)==n
print('Eight direct smaller representation counts agree with the exact formula')
ps=[p for p in range(5,492) if p%3==2 and prime(p)]
m,P,s,n,t=predicted(ps)
assert len(ps)==48 and s==24
assert 2*P*P>27*m*m and t<n*n
assert 10**105<=n<10**106 and 10**210<=t<10**211
print('primes',ps)
print('m',m)
print('P',P)
print('n',n)
print('t',t)
print('Strict inequality exact: t<n^2')
