from fractions import Fraction as Q

# Entirely rational: H is deliberately the square of a rational.
H=Q(16,9)
ZMAX=1-1/H
PI_LO=Q(314159,100000)

def T_upper(d):
    # Kappa[d-1]/Kappa[d] is (d-1)/(d-2) times this ratio in dimension d-2.
    t=Q(1) if d%2 else 4/PI_LO
    for j in range(3 if d%2 else 4,d+1,2):
        t*=Q(j,j-1)
    return t

def moments(d,anchors,cap,N):
    v=[(1-cap/H)**n for n in range(N+1)]
    for j,beta in reversed(list(enumerate(anchors,1))):
        alpha=Q(d-j,2)
        w=[]
        # coefficients are C(n,r) E[U^r(1-U)^(n-r)], U~Beta(alpha,1).
        c0=Q(1)
        base=1-beta/H
        powers=[base**n for n in range(N+1)]
        for n in range(N+1):
            c=c0
            out=Q(0)
            for r in range(n+1):
                out+=c*powers[n-r]*v[r]
                c*= (alpha+r)/(r+1)
            w.append(out)
            c0*=Q(n+1)/(alpha+n+1)
        v=w
    return v

def check(d,k,cap,N=60):
    v=moments(d,[Q(2*j,j+1) for j in range(1,k+1)],cap,N)
    a=Q(d,2)
    c=Q(1)
    s=Q(0)
    for n in range(N+1):
        s+=c*v[n]
        c*= (a+n)/(n+1)
    ratio=ZMAX*(a+N+1)/(N+2)
    tail=c*ZMAX**(N+1)/(1-ratio)
    assert ratio<1
    return 1-T_upper(d)*Q(3,4)**d*(s+tail)

if __name__=='__main__':
    cases=[(1,Q(3,2)),(2,Q(8,5)),(3,Q(8,5))]
    for d in range(5,42):
        z=[check(d,k,c) for k,c in cases]
        print(d,*[round(float(i),8) for i in z])
        assert all(i>Q(361,50000) for i in z), (d,z)
