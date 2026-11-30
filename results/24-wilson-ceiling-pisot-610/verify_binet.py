#!/usr/bin/env python3
"""Exact finite arithmetic underlying the independent Binet proof."""
from fractions import Fraction as F

def require(cond, note):
    if not cond:
        raise ArithmeticError(note)

left,right = F(7,4),F(9,5)
f=lambda x:x**3-2*x*x+x-1
fp=lambda x:(3*x-1)*(x-1)
require(f(F(1,3))==F(-23,27) and f(1)==-1,"root extrema")
require(f(left)<0<f(right),"real-root bracket")
require(3<fp(left)<fp(right)<4,"A denominator bounds")
require(16<9*left-2+5/right and 9*right-2+5/left<18,"A numerator bounds")
require(1/left < F(4,5)**2, "complex modulus")
require(1/right-F(1,8)**2>F(7,10)**2,"complex imaginary part")
require(F(1,4)+F(85,56)**2<4,"B coefficient")
require(128*4**22 < 5**22,"tail cutoff")
require((1+right)**2<8,"tail error")
require(0<1/right-F(5,16) and 1/left+F(5,16)<1,"tail margins")

w=[5,9,16]
while len(w)<24:
    w.append(2*w[-1]-w[-2]+w[-3])
u=[v+1 for v in w]
require(u[:4]==[6,10,17,29],"initial values")
for n in range(4,len(u)):
    require(u[n]==3*u[n-1]-3*u[n-2]+2*u[n-3]-u[n-4],"claimed linear recurrence")
diff=[]
for n in range(22):
    D=u[n]*u[n+2]-u[n+1]**2
    require(0<D<u[n],("ceiling criterion",n,u[n],D))
    diff.append(D)
print("Exact base n=0..21 PASS; determinants:", " ".join(map(str,diff)))
print("All finite rational bounds for the tail PASS")
