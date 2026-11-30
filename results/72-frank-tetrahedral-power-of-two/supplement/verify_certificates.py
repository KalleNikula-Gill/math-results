#!/usr/bin/env python3
"""Exact finite certificates for the A217482 proof, Python standard library."""
from fractions import Fraction as Q
from itertools import product
from math import gcd


def f(x):
    return x*x*x - x + 8


def add(*I):
    return sum(a for a,b in I), sum(b for a,b in I)


def scale(I, n):
    a,b = I
    return (a*n,b*n) if n >= 0 else (b*n,a*n)


def norm(a,b,c):
    # Columns of the multiplication-by-(a+b*theta+c*beta) matrix.
    (u,v,w),(x,y,z),(r,s,t) = ((a,-4*c,-4*(b+c)),
                               (b,a-b,-2*c),
                               (c,2*b+c,a+b+c))
    return u*(y*t-z*s)-v*(x*t-z*r)+w*(x*s-y*r)


def bisection():
    lo,hi = Q(-3),Q(-2)
    for _ in range(200):
        mid=(lo+hi)/2
        if f(mid)<0:
            lo=mid
        else:
            hi=mid
    assert f(lo)<0<f(hi)
    return lo,hi


def beta(t):
    return t*(t+1)/2


def normalized_log(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    z2=z*z
    p=z
    s=Q(0)
    for j in range(65):
        s+=p/(2*j+1)
        p*=z2
    return 2*s,2*s+2*p/(131*(1-z2))


LOG2=normalized_log(Q(2))


def log_scalar(x):
    assert x>0
    k=0
    while x<1:
        x*=2
        k+=1
    while x>2:
        x/=2
        k-=1
    return add(normalized_log(x),scale(LOG2,-k))


def log_interval(x):
    lo,hi=x
    return log_scalar(lo)[0],log_scalar(hi)[1]


def div_by_negative(x,y):
    assert y[0]<=y[1]<0
    bounds=[a/b for a,b in product(x,y)]
    return min(bounds),max(bounds)


def round_outward(x):
    d=10**55
    a,b=scale(x,d)
    return Q(a//1,d),Q(-((-b)//1),d)


def icbrt(n):
    lo,hi=0,1<<((n.bit_length()+2)//3)
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**3<=n:
            lo=mid
        else:
            hi=mid
    assert lo**3<=n<hi**3
    return lo


def main():
    theta = bisection()
    assert Q(-217,100)<theta[0]<theta[1]<Q(-216,100)
    b = beta(theta[1]),beta(theta[0])
    epsilon = add((13,13),scale(theta,6))
    assert Q(1,484)<epsilon[0]<epsilon[1]<Q(1,400)
    pi = [add((-2,-2),scale(theta,-1)),add((-1,-1),b),add((1,1),theta,b)]
    assert all(Q(9,100)<l<h<1 for l,h in pi)
    assert norm(13,6,0)==1
    assert [norm(*u) for u in [(-2,-1,0),(-1,0,1),(1,1,1)]]==[2,2,2]

    maybe=[]
    for a,j,c in product(range(-49,50),range(-19,20),range(-9,10)):
        if norm(a,j,c)!=1:
            continue
        x=add((a,a),scale(theta,j),scale(b,c))
        if x[1]>=epsilon[0] and x[0]<=1:
            maybe.append((a,j,c))
    assert maybe==[(1,0,0),(13,6,0)]

    L=log_interval(epsilon)
    alpha=[round_outward(div_by_negative(log_interval((l**3/2,h**3/2)),L))
           for l,h in pi]
    M=10**20
    # Row: dominant prime, secondary prime if any, nearest numerator,
    # denominator, nearest integer for the secondary logarithmic ratio.
    rows=[
        (0,None,155041744805072328445,157080433716512505086,None),
        (1,2,100678234311724409819,131935931517162067834,164905976430335228993),
        (2,1,149487699645197677025,119600267558397547304,91265083154568717343),
    ]
    for i,j,h,q,r in rows:
        assert M<q<16*10**19
        aq=add(scale(alpha[i],q),(-h,-h))
        err=max(map(abs,aq))
        if j is None:
            assert gcd(h,q)==1 and M*err<Q(1,2)
        else:
            cq=add(scale(alpha[j],q),(-r,-r))
            assert -Q(1,2)<cq[0]<=cq[1]<Q(1,2) and cq[0]*cq[1]>0
            assert min(map(abs,cq))-M*err>Q(1,20)
    assert 48*16*10**19 < 2**73

    sol=[]
    for e in range(1,219,2):
        y=1<<e
        x=icbrt(y)+1
        if x>=9 and f(x)==y:
            sol.append((x,e))
    assert not sol
    assert [(x,f(x)) for x in range(1,9) if f(x)&(f(x)-1)==0]==[
        (1,8),(3,32),(5,128),(8,512)]
    print("Verified: fundamental unit, three rational reductions, and all remaining exponents.")


if __name__=="__main__":
    main()
