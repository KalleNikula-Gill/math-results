from functools import lru_cache
from itertools import groupby
from math import comb

def positions(r,c):
    if r==0 or c==0:
        yield ()
        return
    for first in range(c,0,-1):
        for tail in positions(r-1,first):
            yield (first,)+tail
    yield ()

def moves(p):
    return {p[:i]+p[i+1:] for i in range(len(p))} | {tuple(x-(x>=j) for x in p if x-(x>=j)>0) for j in range(1,p[0]+1)}

def mex(s):
    i=0
    while i in s: i+=1
    return i

@lru_cache(None)
def game(p):
    if not p:return 0,1
    pairs=[game(q) for q in moves(p)]
    return tuple(mex({pair[i] for pair in pairs}) for i in (0,1))

def blocks(p):
    last=0
    B=[]
    for w,group in groupby(p[::-1]):
        B.append((w-last,len(list(group))))
        last=w
    return B

def lr(B):
    i=j=0
    for a,b in B:
        if a!=1 or not b%2:break
        i+=1
    for a,b in B[::-1]:
        if b!=1 or not a%2:break
        j+=1
    return i,j

def transpose(p):
    return tuple(sum(row>=j for row in p) for j in range(1,p[0]+1)) if p else ()

def isstack(p):
    while p and p!=(1,):
        if len(p)!=p[0] or len(p)%2!=1 or len(p)==1:return False
        p=tuple(row-1 for row in p[1:] if row>1)
    return p==(1,)

def odd_test(i,j,e,q):
    @lru_cache(None)
    def u(i,j):
        base={(0,0):0,(0,1):0,(1,0):e,(0,2):q,(1,1):0,(2,0):1-e}
        if (i,j) in base:return base[i,j]
        return int(not ((i and u(i-1,j)) or (j and u(i,j-1))))
    return u(i,j)

F=[0,0,0,0,0,0]
N=10
losing_thick=[]
for p in positions(N,N):
    B=blocks(p)
    i,j=lr(B)
    k=len(B)
    f=min(k,i+j)
    even=(len(p)+(p[0] if p else 0))%2==0
    g,m=game(p)
    assert (g==0)==(even and f%2==0),(p,g,m,'#14')
    assert (m==0)==(even and (f+int(f==k))%2==0),(p,g,m,'#15 zero')
    hook=bool(p and len(p)>1 and p[0]>1 and all(x==1 for x in p[1:]))
    evenhook=hook and len(p)%2==p[0]%2==0
    assert (even and m==1)==(not p or evenhook),(p,g,m,'#15 one')
    F[0]+=1
    if not even:
        C=B[i:k-j]
        if len(C)>1 or min(C[0])>=2:
            assert (m==1)==((i+j)%2==0),(p,B,g,m,'#15 I')
            F[4]+=1
        else:
            if C[0][1]==1:
                B=[(b,a) for a,b in B[::-1]]
                i,j=j,i
                C=B[i:k-j]
            e=int(C[0][1]>=4)
            q=int(j>0 and B[k-j]!=(1,1))
            assert (m==1)==bool(odd_test(i,j,e,q)),(p,B,g,m,'#15 II')
            F[5]+=1
    if g==0 and len(B)==2 and p[-1]>=2 and B[-1][1]>=2 and len(p)<=5 and p[0]<=5:
        losing_thick.append(p)
    if p and g==0:
        for r in range(len(p)+1,N+1):
            for c in range(p[0]+1,N+1):
                if r>=2 and c>=2 and r%2==c%2:
                    h=(c,)+(1,)*(r-1)
                    assert game(h)[0]==0
                    st=(c,)+tuple(1+x for x in p)+(1,)*(r-1-len(p))
                    assert game(st)[0]==0,(p,h,st,'#17')
                    F[2]+=1
    tr=transpose(p)
    if all((a-b)%2==0 for a,b in zip(p+(0,)*len(tr),tr+(0,)*len(p))):
        assert (g!=0)==isstack(p),(p,'#18')
        F[3]+=1
for p in losing_thick:
    for q in losing_thick:
        meld=tuple(p[0]+v for v in q)+p
        assert game(meld)[0]==0,(p,q,meld,'#16')
        F[1]+=1
assert F[0]==comb(2*N,N)
print(F,game.cache_info())
