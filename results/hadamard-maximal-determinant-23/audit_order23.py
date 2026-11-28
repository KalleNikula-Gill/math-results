"""Small, self-contained arithmetic checks for the determinant-band arguments."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, isqrt, prod
from order23_witness import det, verify

T=662671875
S=4**22

@cache
def parts(n,lo=1):
    if not n:return [()]
    return [(j,)+tail for j in range(lo,n+1) for tail in parts(n-j,j)]

def block(b):
    n=sum(b)
    if n==0:return 1
    v=4**(n-1)*5**(n-len(b))*prod(5+s for s in b)*(4-sum(F(s,s+5) for s in b))
    assert v.denominator==1
    return int(v)

def trusted_bounds():
    previous=1
    for m in range(1,24):
        v,b=max((block(p),p) for p in parts(m))
        assert v>20*previous
        if m>=21:print("order",m,"attaining partition",b,"Gram determinant",v)
        if m==21:B21=v
        if m==22:B22=v
        previous=v
    assert B21==1100000000000000*S
    assert previous==505570220947265625*S
    assert 23*T*T-9040*(B21//S)==156082320068359375
    assert 688000000**2*S>20*B22
    b=B21//S
    f=lambda N:F(299,243)*N-F(256,3)*b
    g=lambda N:F(5,4)*N-80*b
    assert f(T*T)>T*T and g(T*T)>T*T
    # This calculation is conditional on rejecting all single edits of simple
    # parents with normalized determinant root at least 690000000.
    P=690000000**2
    for q in (F(243,299)*(P+F(256,3)*b),F(4,5)*(P+80*b)):
        print("conditional integer upper",isqrt((q.numerator-1)//q.denominator))
    r=F(18*11,20+3*11);s=F(8*7,20+3*7)
    assert (F(11,9)+r/81)*T*T-(88-4*r)*b>P
    assert (F(5,4)+s/64)*T*T-(80-4*s)*b>P

def sqrt_interval(x):
    """Two rational endpoints enclosing the square root."""
    q=10**10
    lo=isqrt(x.numerator*q*q//x.denominator)
    return F(lo,q),F(lo+1,q)

def regular_bounds(edit=0):
    for r in range(0,23,2):
        rho=1+4*r;cap=24+4*r
        if edit<0:
            # Use the positive test vector 1+epsilon at the two endpoints and 1
            # elsewhere. Row sums of |A| on those endpoints are r+2.
            lower,upper=sqrt_interval(F((r+1)**2+16))
            eps=(upper-r-1)/4
            cap=24+4*(r+2*eps)
        total=529-rho
        square_sum=23*(23**2+22+8*r)+64*bool(edit)-rho**2
        best=F(0)
        for l in range(22):
            h=22-l
            mean=F(total-l*cap,h)
            var=F(square_sum-l*cap**2,h)-mean**2
            if var<0 or (h==1 and var):continue
            lo,hi=sqrt_interval(var/(h-1)) if h>1 else (F(0),F(0))
            a=mean-lo;b=mean+(h-1)*hi
            if mean+(h-1)*lo>cap or a<=0:continue
            bound=rho*cap**l*a**(h-1)*b
            best=max(best,bound)
        upper=isqrt(best.numerator//(S*best.denominator))
        print("regular degree",r,"exception edit",edit,"integer upper",upper)
        if r not in (2,4):assert upper<T

def log_interval(y):
    """An exact enclosure from 2*atanh((y-1)/(y+1)), after power-of-two scaling."""
    y=F(y);assert y>0
    def around_one(x):
        z=(x-1)/(x+1)
        v=sum(2*z**(2*j+1)/(2*j+1) for j in range(32))
        tail=2*abs(z)**65/(65*(1-z*z))
        return v-tail,v+tail
    k=0
    while y>=2:y/=2;k+=1
    while y<1:y*=2;k-=1
    p,q=around_one(y);a,b=around_one(F(2))
    return p+min(k*a,k*b),q+max(k*a,k*b)

def regular_triangles(edit=0):
    # Cubic Hermite upper polynomial for log on (0,infinity), with double
    # contacts at the rational nodes a,b. Sum it on the 22 nonconstant eigenvalues.
    r=4;t=36 if edit else 28;rho=17
    a,b=(F(77,4),F(75,2)) if edit else (F(75,4),F(71,2));d=b-a
    moments=[23,0,23*r+4*bool(edit),6*t]
    power_s=[(sum(comb(k,j)*(24-a)**(k-j)*4**j*moments[j]
                  for j in range(k+1))-(24+4*r-a)**k)/d**k for k in range(4)]
    n,h1,h2,h3=power_s
    B=3*h2-2*h3
    rational=d*((h1-2*h2+h3)/a+(-h2+h3)/b)
    # The coefficient of tr(A^3) is positive, as is log's third divided difference.
    assert d*(1/a+1/b)-2*log_interval(b/a)[1]>0
    lhs=log_interval(rho)[1]+n*log_interval(a)[1]+max(B*c for c in log_interval(b/a))+rational
    rhs=44*log_interval(2)[0]+2*log_interval(T)[0]
    assert lhs<rhs
    print("regular degree four below target for weighted triangle count <=",t,"and exceptional edit",edit)

def cycle_prime():
    p=229
    G=[[23 if i==j else 3 if (i-j)%23 in (1,22) else -1 for j in range(23)]
       for i in range(23)]
    minor=lambda k:det([row[:k] for row in G[:k]])
    d=isqrt(minor(23)//S)
    assert d==675176043 and minor(23)==S*d*d and d%p==0 and d%(p*p)
    assert minor(22)%p==0 and minor(21)%p==110 and pow(110,114,p)==p-1
    # Rank(G) is 21 mod 229. A rationally integral sign factor would have
    # rank 22. Its 21-dimensional regular part has square discriminant mod p,
    # since the removed hyperbolic plane has determinant -1, a square here.
    print("23-cycle prime",p,"rank",21,"leading regular discriminant",110)

def saturation():
    # Contrast norms projected within twin classes. Include all signed columns
    # up to independent sign changes in computing each class's squared norm.
    for sizes in ((4,4),(2,2),(2,)*4)+tuple((3,)*k for k in range(1,5)):
        kinds=[[F(4*x*(s-x),s) for x in range(s//2+1)] for s in sizes]
        allowed=[v for v in product(*kinds) if sum(v).numerator%5==0]
        assert all(all(x==0 for x in v) for v in allowed)
    kinds=[[F(4*x*(s-x),s) for x in range(s//2+1)] for s in (4,2)]
    possible=[v for v in product(*kinds) if sum(v).numerator%5==0]
    assert possible==[(0,0),(3,2)]
    assert F(20*(4-1),20*(2-1))!=F(3,2)
    print("checked saturated twin-class exclusions")

if __name__=='__main__':
    verify()
    trusted_bounds()
    for edit in (0,1,-1):regular_bounds(edit);regular_triangles(edit)
    cycle_prime()
    saturation()
