"""Standard-library replay of the finite exact inputs to the unbounded proof."""
from fractions import Fraction as F

def mm(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(3))
                       for j in range(3)) for i in range(3))

a=((0,1,0),(0,0,1),(1,-1,2))
pairs=((0,1),(0,2),(1,2))
m=tuple(tuple(a[i][k]*a[j][l]-a[i][l]*a[j][k] for k,l in pairs) for i,j in pairs)
assert m==((0,0,1),(-1,0,2),(0,-1,1))
m2=mm(m,m)
assert mm(m2,m2)==tuple(tuple(int(i==j)-m[i][j]-m2[i][j] for j in range(3)) for i in range(3))
w=[5,9,16]
for _ in range(997):
    w.append(2*w[-1]-w[-2]+w[-3])
u=[w_i+1 for w_i in w]
assert u[:4]==[6,10,17,29]
assert all(F(5,3)<=F(w[i+1],w[i])<=2 for i in (0,1))
assert F(17,10)>F(5,3)
assert sum(F(3,5)**k for k in (2,3,4))==F(441,625)<1
assert [(w[i]*w[i+2]-w[i+1]**2,w[i-1]) for i in range(2,6)]==[(0,9),(7,16),(3,28),(-11,49)]
assert all(2*abs(w[i]*w[i+2]-w[i+1]**2)<=w[i-1] for i in range(2,6))
assert [u[i]*u[i+2]-u[i+1]**2 for i in (0,1)]==[2,1]
q=[6,10]
for _ in range(len(u)-2):
    q.append((q[-1]**2+q[-2]-1)//q[-2])
assert q==u
assert all(u[i]==3*u[i-1]-3*u[i-2]+2*u[i-3]-u[i-4] for i in range(4,len(u)))
print("Exact bases, matrix identity, induction constants, and independent 1000-term replay passed.")
