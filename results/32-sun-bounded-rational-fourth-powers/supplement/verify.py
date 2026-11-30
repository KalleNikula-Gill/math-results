"""Exact replay of a constructive proof of Sun's OEIS A351306."""
from fractions import Fraction as Q
from math import lcm
from random import Random
from hashlib import sha256
import sys

def fourths(n):
    assert n>=0
    if n==0:return Q(0),Q(0),Q(0),Q(0)
    goal=8*1000**8*n
    high=1
    while 255*high**8<goal:high*=2
    low=0
    while high-low>1:
        mid=(high+low)//2
        if 255*mid**8>=goal:high=mid
        else:low=mid
    assert 255*(high-1)**8<goal<=255*high**8
    t=Q(high,1000)
    s=Q(n)/(255*t**8)
    assert Q(123,1000)<s<=Q(1,8)
    return 2*t*t*(1+2*s), abs(t*t*(8*s-Q(1,4))), t*t*(8*s+Q(1,4)), abs(2*t*t*(2*s-1))

def check(n):
    u,v,x,y=fourths(n)
    assert all(z>=0 for z in [u,v,x,y])
    assert u**4+v**4-x**4-y**4==n
    assert x**4+y**4<=n*n
    if n:assert x**4+y**4<Q(n,4)
    d=lcm(*(z.denominator for z in [u,v,x,y]))
    ints=[int(z*d) for z in [u,v,x,y]]
    assert all(z*d==i for z,i in zip([u,v,x,y],ints))
    u,v,x,y=ints
    assert u**4+v**4-x**4-y**4==d**4*n
    assert x**4+y**4<=d**4*n*n
    return d,u,v,x,y

if __name__=='__main__':
    assert ((Q(5,4)**4+Q(3,2)**4)*Q(8,255))==Q(1921,8160)<Q(1,4)
    assert (Q(5,4)**4+Q(377,250)**4)/Q(255*123,1000)<Q(1,4)
    if len(sys.argv)>1:
        n=int(sys.argv[1])
        for k,i in zip(('n','m','U','V','X','Y'),[n,*check(n)]):print(f'{k} = {i}')
    else:
        rng=Random(351306)
        for n in [*range(2501),*(rng.getrandbits(k) for k in range(8,1033,8)),10**500+2026]:
            check(n)
        print('2631 exact certificates verified, including a 501-digit target.')
        ns=10**80+2026
        h=sha256(','.join(map(str,check(ns))).encode()).hexdigest()
        print(f'Additional 81-digit target: certificate SHA-256 {h}')
