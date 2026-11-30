"""Exact checks for the all-index induction. No external packages."""
from fractions import Fraction as F
from itertools import combinations

N=10
I=tuple(tuple(int(i==j) for j in range(N)) for i in range(N))
def mm(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(N))
                       for j in range(N)) for i in range(N))
A=((0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1),(1,2,3,3,2))
pairs=tuple(combinations(range(5),2))
M=tuple(tuple(A[i][k]*A[j][l]-A[i][l]*A[j][k] for k,l in pairs) for i,j in pairs)
powers=[I]
for _ in range(12):
    powers.append(mm(powers[-1],M))
c=(-1,6,-14,22,-40,80,-112,54,18,8)
assert all(powers[12][i][j]==sum(c[b]*powers[b][i][j] for b in range(10))
           for i in range(N) for j in range(N))
assert sum(abs(v)*F(3)**(i-12) for i,v in enumerate(c))==F(498727,531441)<1
w=[31,101,331,1081,3531]
for _ in range(995):
    w.append(2*w[-1]+3*w[-2]+3*w[-3]+2*w[-4]+w[-5])
assert all(3*w[i]<=w[i+1] and 2*w[i+1]<=7*w[i] for i in range(5))
assert all(abs(w[i]*w[i+2]-w[i+1]**2)<=w[i] for i in range(8,20))
assert all(v%10==1 for v in w)
u=[(v-1)//10 for v in w]
res=[100*(u[i+1]**2-u[i]*u[i+2]) for i in range(8)]
assert res==[100,900,1500,8500,1100,85600,224800,498400]
assert all(0<x<100*u[i] for i,x in enumerate(res))
assert F(29,4)*31<10*30
a=[3,10]
for _ in range(len(w)-2):
    a.append(a[-1]**2//a[-2])
assert a==u
assert all(u[i]==3*u[i-1]+u[i-2]-u[i-4]-u[i-5]-u[i-6]
           for i in range(6,len(u)))
print("Exact matrix identity, induction bases and constants, and direct 1000-term replay passed.")
