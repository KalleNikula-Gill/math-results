#!/usr/bin/env python3
from math import gcd

assert pow(10,3,91)==90
for d in (6,12,18,24):
    n=10*(10**d-1)//91
    assert 91*n==10*(10**d-1)
    assert 10**(d-1)<n<10**d
    for r in range(1,9):
        X=10**(d*r//2+1)
        den1,den2=(13,7) if (d//6*r)%2 else (7,13)
        a,b=divmod(X-3,den1),divmod(X+3,den2)
        assert a[1]==b[1]==0 and min(a[0],b[0])>1
        assert a[0]*b[0]==int(str(n)*r+'1')
assert 1098901==769*1429
print('Small family exact; n=109890 gives 1098901=(769)(1429) at r=1')

def giant(t):
    c,f=641,19841
    assert c*f==12718081 and c%20==f%20==1
    assert pow(10,32,c)==1 and pow(10,32,f)==f-1
    assert t%64==32
    x=10**t
    A,ra=divmod(x-1,c);B,rb=divmod(x+1,f)
    assert ra==rb==0 and A>B and A%20==19 and B%20==1
    v=(A+B)//2;u=(A-B)//2;D=A*B
    assert v%10==0 and gcd(v,u)==1
    assert v*v-u*u==D and D*c*f==x*x-1 and D>x-1
    assert vx_minus_u(v,x,u)>D
    n=c*f*(v*v//10)
    assert (10241*x-9600)**2==127180810*n
    assert x*x//10<n<x*x and gcd(v*v//10,D)==1
    return n

def vx_minus_u(v,x,u):return v*x-u
n=giant(500000)
print('Primitive counterexample with exactly 1,000,000 digits certified')
