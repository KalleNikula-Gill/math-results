"""Find exact compact Hamilton certificates for the finite nonzero shifts."""
from field_model import Field
from math import gcd
from random import Random
import time,sys
from collections import Counter

def pair(F,a,R):
    n=F.M//2;E=F.exp;P=F.isprim
    if F.e==1:
      A=lambda j:P[(E[2*j+1]+a)%F.p]
    else:
      A=lambda j:P[F.add(E[2*j+1],a)]
    for _ in range(160):
        i=R.randrange(n)
        if not A(i):continue
        for _ in range(35):
            j=R.randrange(n)
            if gcd(i-j,n)==1 and A(j):return (2*i+1,2*j+1)
    L=[i for i in range(n) if A(i)]
    for ii,i in enumerate(L):
        for j in L[ii+1:]:
            if gcd(i-j,n)==1:return (2*i+1,2*j+1)
    return None

def triple(F,a,R):
    M=F.M;E=F.exp;P=F.isprim
    A=lambda j:P[E[j]^a]
    for _ in range(700):
        i=R.randrange(M);j=R.randrange(1,M)
        if gcd(j,M)==1 and A(i) and A((i+j)%M) and A((i-j)%M):return (i,j)
    L=[i for i in range(M) if A(i)]
    for i in L:
        for u in L:
            j=(u-i)%M
            if gcd(j,M)==1 and A((i-j)%M):return (i,j)
    return None

def search(F,a,R,cap=2000000):
    M=F.M;E=F.exp;P=F.isprim
    allowed=[P[F.add(a,x)] for x in E]
    D=[sum(1<<j for j in range(M) if i!=j and allowed[(i+j)%M]) for i in range(M)]
    A=min(range(M),key=lambda j:D[j].bit_count())
    Pth=[A];nodes=0
    def bits(x):
        while x:
            a=x&-x;x^=a;yield a.bit_length()-1
    def dfs(v,L):
        nonlocal nodes
        nodes+=1
        if nodes>cap:raise RuntimeError
        if not L:return bool(D[v]>>A&1)
        if not D[A]&L:return False
        C=[((D[u]&L).bit_count(),R.randrange(100000),u) for u in bits(D[v]&L)]
        C.sort()
        for _,__,u in C:
            H=L^(1<<u);S=H|(1<<u)|(1<<A)
            if any((D[w]&S).bit_count()<2 for w in bits(H)):continue
            # Connectivity of remaining path vertices modulo the endpoints.
            seen=1<<u;new=seen
            while new:
                Z=0
                for w in bits(new):Z|=D[w]
                new=Z&S&~seen;seen|=new
            if seen!=S:continue
            Pth.append(u)
            if dfs(u,H):return True
            Pth.pop()
        return False
    try:ok=dfs(A,((1<<M)-1)^(1<<A))
    except RuntimeError:return 'CAP',None,nodes
    return ('yes',tuple(Pth),nodes) if ok else ('NO',None,nodes)

if __name__=='__main__':
    T=time.monotonic(); counts=Counter()
    for line in open(sys.argv[1]):
        q,p,e,k,rad=map(int,line.split())
        F=Field(p,e);assert F.q==q and F.rad==rad
        print('FIELD',q,p,e,F.param,rad,flush=True)
        R=Random(318*173+q)
        for j in range(rad):
            a=F.exp[j]
            rec=pair(F,a,R) if q%2 else triple(F,a,R)
            if rec:
                K='PAIR' if q%2 else 'TRIPLE';counts[K]+=1
                print(K,j,*rec)
            else:
                if F.M>500:
                    print('FALLBACK_LARGE',q,j,a,flush=True);counts['FALLBACK_LARGE']+=1;continue
                typ,ans,nodes=search(F,a,R)
                if ans:
                    print('CYCLE',j,*ans);counts['CYCLE']+=1
                else:
                    print(typ,q,j,a,nodes,flush=True);counts[typ]+=1
        print('END',q,flush=True)
    print('DONE',sorted(counts.items()),'seconds',time.monotonic()-T)
