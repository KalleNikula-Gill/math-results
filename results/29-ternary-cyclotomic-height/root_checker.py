"""Independent exact polynomial-identity replay for submitted cyclotomic construction."""
from math import gcd
from random import Random

def parameters(p, ell):
    q=ell*p-2
    e=1 if p%6==1 else -1
    b=(p-e)//6
    a,d=2*b+e,4*b+e
    w=(ell*d-1)//2
    if e==1:
        u=b*(ell+1)
        s=2*b*q
    else:
        u=4*b*ell-1
        s=u*p-(2*b-1)*q
    t=(a+p*((p*w-a)*pow(p,-1,q)%q))%(p*q)
    U=u*p% (p*q)
    assert gcd(t,p)==1 and 0<=s<(p-1)*(q-1),(p,ell,t,s)
    return q,t,U,s

def bincoef(j,p,q):
    # Formula from (1-x^pq)(1-x)/((1-x^p)(1-x^q)).
    # j<pq: unique representation in nonnegative p,q multiples, if any.
    def semigroup(n):
        return n>=0 and (n*pow(q,-1,p)%p)*q<=n
    return semigroup(j)-semigroup(j-1)

def coefficient(p,ell):
    q,t,U,s=parameters(p,ell)
    N=p*q
    val=0
    for i in range(p):
        j=(U-t*i)%N
        k=(U-t*(q+i))%N
        val+=(bincoef(j,p,q) if j<=s else 0)
        val-=(bincoef(k,p,q) if k<=s else 0)
    return val

def run():
    cases=0
    for p in range(7,2500,2):
        if p%3==0:continue
        for ell in [3,5,7,9,11,17,31,77,301,1001,10**12+1]:
            assert coefficient(p,ell)==(p+1)//2,(p,ell)
            cases+=1
    rng=Random(6346)
    for _ in range(200):
        p=6*rng.randrange(100,2500)+rng.choice([-1,1]);ell=2*rng.randrange(1,10000)+1
        assert coefficient(p,ell)==(p+1)//2,(p,ell)
        cases+=1
    print('Checked independent arithmetic construction at', cases, 'odd coprime pairs, including huge multiplier')
if __name__=='__main__':run()
