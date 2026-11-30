"""Exact small witnesses and small exponent-one analytic cases."""
from math import isqrt
def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
def signature(n):
    fs=[]
    p=2
    while p*p<=n:
        a=0
        while n%p==0:
            n//=p
            a+=1
        if a:fs.append(a)
        p+=1
    if n>1:fs.append(1)
    return sorted(fs)
rows=[
    (2,1,23,1,23), (3,1,307,1,307), (4,1,67,2,4489),
    (5,1,50021,1,50021), (6,2,300007,1,600014),
    (8,1,431,3,80062991), (9,1,30011,2,900660121),
    (16,1,6329,4,1604502443050081),
]
assert signature(1)==[]
for n,K,q,e,N in rows:
    assert prime(q) and K%q and N==K*q**e
    assert len(str(N))==n and str(N).startswith(str(n))
    assert sorted(signature(K)+[e])==signature(n)
exception={1}|{row[0] for row in rows}
for n in sorted(set(range(1,24))-exception):
    p=next(p for p in range(2,n+1) if prime(p) and n%p==0 and n%(p*p)!=0)
    X=p*10**(n-len(str(n)))
    assert X>396738 and X>n
print('Verified all eight small explicit witnesses and the exponent-one sizes.')
