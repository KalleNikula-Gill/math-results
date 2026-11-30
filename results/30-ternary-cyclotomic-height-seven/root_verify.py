"""Independent verification from the cyclotomic product; no packages required."""
from math import isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def data(p,q):
    if q==6*p-1:
        a=(p+1)//2
        return a,(q-1)//2,0,a-7,5*p+(a-2)*q
    if (p,q)==(17,43): return 9,1,1,1,284
    if (p,q)==(19,47): return 9,1,6,8,358
    if 2*q==5*p-1:
        a=(p-1)//2
        v=a-3
        P=4*p+v*q
        m=(q+3-v)*p-q-(a+1)*p
        return a,1,4,v,max(P,m)
    assert 2*q==5*p+1
    a=(p+1)//2
    P1=(q-p+1)*p+q
    J0=(q-1)*p-q
    return a,1,q-1,p-1,max(J0-a*q,P1)

def coefficient(p,q,t,U,T):
    pq=p*q
    qi=pow(q,-1,p)
    def semigroup(i):
        return int(i>=0 and (qi*i%p)*q<=i)
    def b(i):
        return semigroup(i)-semigroup(i-1) if i<=T else 0
    return sum(b((U-m*t)%pq)-b((U-(m+q)*t)%pq) for m in range(p))

def raw_product(p,q,r,K):
    assert K<p*q*r
    pq,pr,qr=p*q,p*r,q*r
    def count(i):
        if i<0:return 0
        return sum((i-w*qr-v*pr)//pq+1
                   for w in range(i//qr+1)
                   for v in range((i-w*qr)//pr+1))
    vals=(p,q,r)
    return sum((-1)**mask.bit_count()*count(K-sum(vals[j] for j in range(3) if mask>>j&1))
               for mask in range(8))

def pair(p,q):
    a,w,u,v,T=data(p,q)
    pq=p*q
    t=a+p*((w-a*pow(p,-1,q))%q)
    U=(u*p+v*q)%pq
    return t,U,T

if __name__=='__main__':
    for p,q in [(17,43),(19,47),(17,101),(43,107),(29,73)]:
        assert prime(p) and prime(q)
        t,U,T=pair(p,q)
        r=pow(t,-1,p*q)
        while r<=p*q or not prime(r):r+=p*q
        K=T*r+r*(U-T)%(p*q)
        v=raw_product(p,q,r,K)
        assert v==7==coefficient(p,q,t,U,T)
        print(f'p={p} q={q} r={r} K={K} coefficient={v}')
    count=0
    for p in range(13,3500,2):
        if not prime(p):continue
        for q in [6*p-1,(5*p-1)//2,(5*p+1)//2]:
            if (q!=6*p-1 and abs(2*q-5*p)!=1) or not prime(q):continue
            t,U,T=pair(p,q)
            assert coefficient(p,q,t,U,T)==7,(p,q,t,U,T)
            count+=1
    print(f'{count} eligible prime pairs through p<3500 replayed exactly')
