"""Exact auxiliary calculations for the independent Rouché/Binet proof."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

centers=((2305,0),(-501,458),(-501,-458),(348,905),(348,-905))
C=[(F(a,1000),F(b,1000)) for a,b in centers]
r=F(1,100)
p=(-1,-1,-1,0,-2,1) # P coefficients low-to-high

def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,b):return a[0]*b,a[1]*b

for c in C:
    W=[(F(1),F(0))]
    for _ in range(5):W.append(mul(W[-1],c))
    Q=[]
    for j in range(6):
        x=F(0),F(0)
        for k in range(j,6):x=add(x,scale(W[k-j],p[k]*comb(k,j)))
        Q.append(x)
    norm=lambda z:abs(z[0])+abs(z[1])
    err=norm(Q[0])+sum(norm(Q[j])*r**j for j in range(2,6))
    lb=max(abs(v) for v in Q[1])*r
    assert err<lb
    print('disk',c,'Taylor upper',err,'linear lower',lb)
for a,b in combinations(C+[(F(1),F(0))],2):
    assert sum((x-y)**2 for x,y in zip(a,b))>(F(1,2)+2*r)**2
assert 2<C[0][0]-r<C[0][0]+r<F(7,3)
for a,b in C[1:]:assert a*a+b*b < (F(49,50)-r)**2
assert 640*F(49,50)**600 < F(1,100)
assert F(4,3)*5*F(7,3)**4 < 220
assert 4*F(5,36)>F(169,1250)
assert 4*F(4,9)>F(13,50)+F(169,1250)

b=[2,5]
while len(b)<6:b.append(b[-1]**2//b[-2])
assert b==[2,5,12,28,65,150]
# Verify numerator of the rational generating function against recurrence.
den=[1,-3,2,-1,0,0,1]
num=[sum(b[n-j]*den[j] for j in range(n+1)) for n in range(6)]
assert num==[2,-1,1,0,0,-1]
while len(b)<602:b.append(3*b[-1]-2*b[-2]+b[-3]-b[-6])
for n in range(600):
    D=b[n+1]**2-b[n]*b[n+2]
    assert 0<=D<b[n],n
print('600 finite floor gaps, all disk bounds, coefficients and uniform tail verified')
