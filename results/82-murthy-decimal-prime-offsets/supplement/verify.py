from math import gcd, isqrt
L=1111110
rows=[(9351,(7,11,13,11,37,11)),(46927,(7,11,37,11,13,11))]
assert gcd(46927,L)==1
for (r,ds),want in zip(rows,(0,1)):
    assert gcd(r,10)==1 and r%3==want and L%30==0
    for k,p in enumerate(ds):
        assert p>1 and all(p%d for d in range(2,isqrt(p)+1))
        assert p<r and L%p==0 and pow(10,6,p)==1 and (pow(10,k,p)+r)%p==0
    print('Six proper divisors',r,ds)
def index(r):
    assert gcd(r,10)==1
    return 4*(r//10)+[1,3,7,9].index(r%10)
assert [index(r) for r,_ in rows]==[3740,18770]
R=L*10**999993+46927
assert 10**999999<=R<10**1000000
assert R%L==46927
print('Certified: million-digit offset, same six divisibility checks')
h=607
assert h>1 and all(h%d for d in range(2,isqrt(h)+1))
Q=(1<<h)-1
s=4
for _ in range(h-2):
    s=(s*s-2)%Q
assert s==0
m=59915658
r=m*Q+1
assert r%L==46927 and Q*Q>r and pow(2,r-1,r)==1 and gcd(pow(2,m,r)-1,r)==1
assert 10**190<=r<10**191
print('Certified 191-digit prime offset',r)
