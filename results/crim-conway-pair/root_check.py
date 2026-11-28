"""Optional independent replay of the zero and value-one rules using raw partitions."""
from functools import cache
from sys import argv

def conjugate(p):
    return tuple(sum(x >= j for x in p) for j in range(1, (p[0] if p else 0)+1))

def options(p):
    q = conjugate(p)
    return {p[:i] + p[i+1:] for i in range(len(p))} | {
        conjugate(q[:i]+q[i+1:]) for i in range(len(q))}
def mex(values):
    i=0
    while i in values: i+=1
    return i

@cache
def pair(p):
    if not p:return 0,1
    vals = [pair(q) for q in options(p)]
    return mex({a for a,b in vals}), mex({b for a,b in vals})

def rules(p):
    if not p:return True,False,True
    blocks=[]
    for w in reversed(p):
        if blocks and w==prev:
            a,b=blocks[-1];blocks[-1]=(a,b+1)
        else:
            blocks.append((w-(prev if blocks else 0),1))
        prev=w
    k=len(blocks);i=j=0
    for a,b in blocks:
        if a==1 and b%2:i+=1
        else:break
    for a,b in reversed(blocks):
        if a%2 and b==1:j+=1
        else:break
    e=(len(p)+p[0])%2==0
    f=min(k,i+j)
    hook=len(p)%2==0 and p[0]%2==0 and all(w==1 for w in p[1:])
    return e and f%2==0,e and (f+(f==k))%2==0,hook

def positions(rows,cols):
    if rows==1:yield (cols,)
    else:
        for s in range(1,cols+1):
            for p in positions(rows-1,s):yield (cols,)+p

total=1
assert pair(())==(0,1)
for n in range(2,int(argv[1])+1):
    for r in range(1,n):
        for p in positions(r,n-r):
            g,m=pair(p)
            gz,mz,hook=rules(p)
            assert (g==0)==gz and (m==0)==mz and ((g,m)==(0,1))==hook,(p,g,m)
            if (len(p)+p[0])%2==0:assert (m==1)==hook,(p,g,m)
            total+=1
print(f'Verified {total:,} raw positions through perimeter {argv[1]}.')
