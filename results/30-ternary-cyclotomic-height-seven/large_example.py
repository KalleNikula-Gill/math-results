"""Large exact illustrative example; completely deterministic."""
from math import gcd
from root_verify import prime, pair, coefficient
F=2**128
for p in range(100003,101000,2):
    q=6*p-1
    if not(prime(p) and prime(q)):continue
    pq=p*q
    t,U,T=pair(p,q)
    k0=(pow(t,-1,pq)-1)*pow(F,-1,pq)%pq
    for j in range(1,4096):
        k=k0+j*pq
        if k%2==0:continue
        r=k*F+1
        if pow(3,r-1,r)!=1 or gcd(pow(3,(r-1)//2,r)-1,r)!=1:continue
        assert pq<r<F**2
        # For any prime s dividing r, the order of 3 modulo s
        # divides r-1 but not (r-1)/2, so F divides s-1.
        # Two prime factors would give r>F^2.
        assert pow(r,-1,pq)==t
        K=T*r+r*(U-T)%pq
        assert coefficient(p,q,pow(r,-1,pq),K*pow(r,-1,pq)%pq,K//r)==7
        for label,num in [('p',p),('q',q),('r',r),('pqr',p*q*r),('K',K),('coefficient',7),('r_minus_one_over_2_to_128',k),('Pocklington_base',3)]:
            print(f'{label} = {num}')
        raise SystemExit
raise ValueError('example not found')
