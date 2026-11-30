#!/usr/bin/env python3
nmax=3*2**18-18-1
seen=bytearray(2*nmax+40)
seen[1]=1
first={}
j=2
for n in range(2,nmax+1):
    j=max(n,j)
    while seen[j]:
        j+=1
    seen[n+j]=1
    first.setdefault(j-n,n)
assert all(first[k]==3*2**k-k-1 for k in range(2,19))
print(f'Greedy replay: all first hits k=2..18 verified through n={nmax}.')
k=1000
span=3
height=2
previous=0
for j in range(k):
    previous+=span
    span*=2
    height+=1
pos=2+previous-k
assert height==k+2 and pos==3*2**k-k-1 and len(str(pos))==302
print(f'First index at level {k}: {pos}')
