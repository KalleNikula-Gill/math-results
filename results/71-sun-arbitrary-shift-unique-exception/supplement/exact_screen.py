"""Exact analytic screen for nonzero shifts, all prime powers q<=100,000."""
from fractions import Fraction as F
from math import isqrt, prod
from collections import Counter
import sys
def sieve(n):
    s=list(range(n+1))
    for i in range(2,isqrt(n)+1):
        if s[i]==i:
            for j in range(i*i,n+1,i):
                if s[j]==j:s[j]=i
    return s
def factors(x,s):
    L=[]
    while x>1:
        p=s[x];L.append(p)
        while x%p==0:x//=p
    return L
def passes(q,L):
    M=q-1;rad=prod(L);f=M//rad*prod(p-1 for p in L)
    rt=isqrt(q)
    if rt*rt<q:rt+=1
    for m in range(1,len(L)+1):
        tail=L[m:];r=len(tail)
        T=prod(tail);B=T-sum(T//p for p in tail)
        if B<=0:continue
        E=M//rad*prod(p-1 for p in L[:m])
        Fp=E*B
        Wp=E*(1<<m)*((r-1)*T+2*B)
        if Fp<=1:continue
        s=(Fp+(Wp-Fp)*rt+Fp-2)//(Fp-1)
        t=s+(M+Fp-2)//(Fp-1)
        if M>t and (f-2-t)*(M-t)>=2*s*s:return True
    return False
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 100000
    sp=sieve(N);H=[];n=0
    for p in range(2,N+1):
        if sp[p]!=p:continue
        q=p;e=1
        while q<=N:
            if q>7:
                n+=1;A=factors(q-1,sp)
                if not passes(q,A):H.append((q,p,e,len(A),prod(A)))
            q*=p;e+=1
    for x in sorted(H):print(*x)
    print('DONE',n,len(H),sum(x[-1] for x in H),max(x[0] for x in H),file=sys.stderr)
