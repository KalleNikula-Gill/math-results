"""Generate and verify an exact large-index instance; Python standard library only."""
from math import isqrt, gcd
from root_checker import parameters

def prime_small(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def build():
    for p in range(100003,200000,2):
        q=3*p-2
        if not(prime_small(p) and prime_small(q)):continue
        q,t,U,T=parameters(p,3)
        N=p*q
        F=2**120
        r0=pow(t,-1,N)
        k0=(r0-1)*pow(F,-1,N)%N
        for i in range(1,1024):
            k=k0+i*N
            if k%2==0:continue
            r=k*F+1
            assert r<F*F
            for a in (2,3,5,7,11,13):
                if pow(a,r-1,r)==1 and gcd(pow(a,(r-1)//2,r)-1,r)==1:
                    K=T*r+r*(U-T)%N
                    inp=(p,q,r,K,a,k)
                    return inp
    raise ValueError('No certificate selected')

def verify(p,q,r,K,a,k):
    assert prime_small(p) and prime_small(q) and q==3*p-2 and r>q
    F=2**120
    assert k%2==1 and r==k*F+1 and F**2>r
    assert pow(a,r-1,r)==1 and gcd(pow(a,(r-1)//2,r)-1,r)==1
    # For every prime divisor s of r, the order of a mod s contains
    # the full factor 2^120. Thus s>=2^120+1 and r<2^240 forces primality.
    N=p*q
    t=pow(r,-1,N)
    U=(t*K)%N
    T=K//r
    h=(p-1)//2
    qi=pow(q,-1,p)
    def ind(n):return int(n>=0 and (n*qi%p)*q<=n)
    def A(j):return ind(j)-ind(j-1) if j<=T else 0
    ans=sum(A((U-t*m)%N)-A((U-t*(m+q))%N) for m in range(p))
    assert ans==h+1
    return ans

if __name__=='__main__':
    values=build()
    p,q,r,K,a,k=values
    ans=verify(*values)
    for name,n in zip(('p','q','r','K','Pocklington base','(r−1)/2^120'),values):
        print(f'{name} = {n}')
    print(f'pqr = {p*q*r}')
    print(f'Coefficient = {ans}')
