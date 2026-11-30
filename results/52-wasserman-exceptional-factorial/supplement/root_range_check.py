"""Independent exact maximal-merge obstruction for the finite factorial range."""
from math import isqrt
from bisect import bisect_right

B=4_000_000
s=bytearray(b'\1')*(B+1)
s[:2]=b'\0\0'
for p in range(2,isqrt(B)+1):
    if s[p]:
        s[p*p::p]=b'\0'*((B-p*p)//p+1)
P=[p for p in range(2,B+1) if s[p]]
sp=[0]*10_000
for p in P:
    if p>=10000:break
    for m in range(p,10000,p):
        if not sp[m]:sp[m]=p
a=[0]*len(P)
pindex={p:i for i,p in enumerate(P) if p<10000}
R=0
unruled=[]
for n in range(2,10000):
    w=n
    while w>1:
        z=sp[w];w//=z;a[pindex[z]]+=1;R+=1
    L=P[R].bit_length()-1
    assert L*L<10000
    a0=0;c0=0
    candidates=[]
    for C in range(4,L*L+1):
        while a0<len(P) and P[a0]<=C:
            c0+=a[a0];a0+=1
        if sp[C]==C:continue
        u=C//sp[C]
        if u>L:continue
        if P[R-c0]**u<=P[R]:
            candidates.append(C)
    if candidates:
        unruled.append((n,candidates))
print('Unruled indices and possible largest composite blocks:',unruled)
print('Exact maximal-merge obstruction checks all n=2..9999.')
assert all(n<53 for n,C in unruled)
