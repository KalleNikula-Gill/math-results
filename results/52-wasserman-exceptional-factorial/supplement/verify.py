"""Exact finite certificate for the Wasserman factorial conjecture."""
import sys
from bisect import bisect_right
from collections import Counter
from math import isqrt,prod

CAP=9999
MAXPRIME=1000000  # verified sufficient below, not assumed

def prime_sieve(N):
    flags=bytearray(b"\1")*(N+1)
    flags[0]=flags[1]=0
    for p in range(2,isqrt(N)+1):
        if flags[p]:
            flags[p*p::p]=b"\0"*((N-p*p)//p+1)
    return [p for p in range(2,N+1) if flags[p]]

primes=prime_sieve(MAXPRIME)
Amax=(MAXPRIME.bit_length()-1)**2
factors={}
for a in range(2,Amax+1):
    m=a;fs=Counter()
    for p in primes:
        if p*p>m:break
        while m%p==0:
            fs[p]+=1;m//=p
    if m>1:fs[m]+=1
    factors[a]=tuple(sorted(fs.items()))

def factorial_counts(n):
    Q={}
    for p in primes[:bisect_right(primes,n)]:
        e=0;m=n
        while m:
            m//=p;e+=m
        Q[p]=e
    return Q

def largest_merge_ok(Q):
    R=sum(Q.values())
    assert 0<R<=len(primes)
    U=primes[R-1]
    L=U.bit_length()-1
    cands=[]
    prefix=[0]
    for f in Q.values():prefix.append(prefix[-1]+f)
    for a in range(4,L*L+1):
        fs=factors[a]
        q=fs[0][0]
        if q==a:continue
        u=a//q
        if u>L:continue
        j=R-prefix[bisect_right(primes,a,0,len(Q))]
        if primes[j]**u>U:continue
        if any(Q.get(p,0)<e for p,e in fs):continue
        cands.append(a)
    return U,cands

def solve(Q,U,cands):
    R=sum(Q.values())
    original=sorted((p for p,e in Q.items() for _ in range(e)),reverse=True)
    canonical=prod(p**(q-1) for p,q in zip(primes,original))
    best=canonical;best_fac=tuple(original)
    if not cands:return best,best_fac,canonical,1
    A=max(cands)
    comps=[a for a in range(4,A+1) if factors[a][0][0]<a and 2**(a//factors[a][0][0])<=U]
    Z=sorted(Q,reverse=True); C=Q.copy()
    tested=0
    def descend(lim,i,value,chosen,has_merge):
        nonlocal best,best_fac,tested
        q=next((z for z in Z if C[z]),0)
        if not q:
            tested+=1
            if value<best:best,best_fac=value,chosen
            return
        if q>lim:return
        p=primes[i]
        if p*p>U:
            tail=tuple(z for z in Z for _ in range(C[z]))
            value*=prod(w**(z-1) for w,z in zip(primes[i:],tail))
            tested+=1
            if value<best:best,best_fac=value,chosen+tail
            return
        # In any decreasing partition the next singleton, if used, must be
        # the largest unused prime. Otherwise the larger prime cannot occur later.
        C[q]-=1
        descend(q,i+1,value*p**(q-1),chosen+(q,),has_merge)
        C[q]+=1
        for a in (comps if has_merge else cands):
            if a<q or a>lim:continue
            F=factors[a]
            if p**(a//F[0][0])>U:continue
            if any(C.get(z,0)<e for z,e in F):continue
            for z,e in F:C[z]-=e
            descend(a,i+1,value*p**(a-1),chosen+(a,),True)
            for z,e in F:C[z]+=e
    descend(max(Z[0],A),0,1,tuple(),False)
    assert C==Q
    return best,best_fac,canonical,tested

def main():
    cap=min(int(sys.argv[1]),CAP) if len(sys.argv)>1 else CAP
    compatible=0;total_cases=0;largest_uncertainty=0
    for n in range(2,cap+1):
        Q=factorial_counts(n)
        U,cands=largest_merge_ok(Q)
        if not cands:continue
        compatible+=1;largest_uncertainty=n
        b,F,G,trees=solve(Q,U,cands)
        total_cases+=trees
        if n==4:
            assert b==360 and G==420 and F==(4,3,2)
        else:
            assert b==G,(n,b,G,F)
        print("FINITE",n,"max-merge candidates",cands,"partitions tested",trees,
              "exception" if n==4 else "canonical")
    print("FINAL n=0.."+str(cap),"largest candidate-bearing n",largest_uncertainty,
          "candidate-bearing n count",compatible,"partitions tested",total_cases,"only exception n=4")
if __name__=="__main__":main()
