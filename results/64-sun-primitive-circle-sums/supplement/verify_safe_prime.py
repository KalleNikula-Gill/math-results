from math import gcd
F=2**120
q=6847*F+1
p=2*q+1
assert p==18202448174278637963544733883479038623747
assert F*F>q and pow(3,q-1,q)==1 and gcd(pow(3,(q-1)//2,q)-1,q)==1
assert q*q>p and pow(2,p-1,p)==1 and gcd(pow(2,2,p)-1,p)==1
# Pocklington, first with known factor 2^120, then with prime q.
h=4
assert h!=1 and pow(h,q,p)==1 and pow(1+h,q,p)==p-1
a=-pow(1+h,-1,p)%p
b=h*a%p
c=1
d=h*c%p
assert len({a,b,c,d})==4 and (a+b)%p==p-1
u=(a+c)%p; v=(b+d)%p
for w in (u,v):
    assert pow(w,q,p)==p-1 and w!=p-1 and pow(w,2,p)!=1
print(f'Certified p={p}; cycle length {q}.')
print(f'Old edges: ({a}, {b}), ({c}, {d}).')
print(f'New primitive sums: {u}, {v}.')

from math import isqrt
prev=2147483647
assert all(prev%d for d in range(2,isqrt(prev)+1))
chain=[
    85253262539898169,
    199855231687271397976295385781307,
    2870377039889727698798465402950535629323579294894690953917481,
    5740754079779455397596930805901071258647158589789381907834963,
]
for N in chain:
    assert (N-1)%prev==0 and prev*prev>N
    assert pow(2,N-1,N)==1 and gcd(pow(2,(N-1)//prev,N)-1,N)==1
    prev=N
p=chain[-1];q=chain[-2]
assert len(str(p))==61 and p==2*q+1
h=4;c=1
assert pow(h,q,p)==1 and pow(1+h,q,p)==p-1
a=-pow(1+h,-1,p)%p;b=h*a%p
d=h*c%p
assert len({a,b,c,d})==4 and (a+b)%p==p-1
u=(a+c)%p;v=(b+d)%p
assert all(pow(t,q,p)==p-1 and pow(t,2,p)!=1 for t in (u,v))
print(f'Certified p={p}; cycle length {q}.')
print(f'Old edges: ({a}, {b}), ({c}, {d}).')
print(f'New primitive sums: {u}, {v}.')
