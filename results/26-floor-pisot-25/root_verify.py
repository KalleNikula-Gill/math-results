"""Exact standard-library checks for all finite inputs to the proof."""
from fractions import Fraction as F
from itertools import combinations

N=10
I=tuple(tuple(int(i==j) for j in range(N)) for i in range(N))
def mm(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(N))
                      for j in range(N)) for i in range(N))
A=((0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1),(1,1,1,0,2))
P=tuple(combinations(range(5),2))
M=tuple(tuple(A[i][k]*A[j][l]-A[i][l]*A[j][k] for k,l in P) for i,j in P)
powers=[I]
for i in range(17):
    powers.append(mm(powers[-1],M))
c=(136,-172,-276,245,-220,-1324,1240,868,12,-380)
assert all(powers[17][i][j]==sum(c[b]*powers[b][i][j] for b in range(10))
           for i in range(N) for j in range(N))
assert sum(abs(v)*F(10,23)**(17-j) for j,v in enumerate(c))==F(126928491906926000000000,141050039560662968926103)<F(9,10)
w=[9,21,49,113,261]
for _ in range(995):
    w.append(2*w[-1]+w[-3]+w[-4]+w[-5])
assert all(F(23,10)<=F(w[i+1],w[i])<=F(7,3) for i in range(5))
assert all(abs(w[i]*w[i+2]-w[i+1]**2)<=w[i] for i in range(11,28))
assert F(25,9)*9<4*8
assert all(v%4==1 for v in w)
u=[(v-1)//4 for v in w]
small=[u[i+1]**2-u[i]*u[i+2] for i in range(11)]
assert small==[1,4,4,25,10,16,164,484,1204,1435,1556]
assert all(0<d<u[i] for i,d in enumerate(small))
a=[2,5]
for _ in range(len(w)-2):
    a.append(a[-1]**2//a[-2])
assert a==u
assert all(u[i]==3*u[i-1]-2*u[i-2]+u[i-3]-u[i-6] for i in range(6,len(u)))
print("Exact matrix identity, induction bases and constants, and direct 1000-term replay passed.")
