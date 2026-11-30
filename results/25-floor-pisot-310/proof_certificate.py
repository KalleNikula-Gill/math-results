"""Exact finite checks used in the proof of the floor-Pisot recurrence."""
from fractions import Fraction as Q
from math import comb

F = (-1, -2, -3, -3, -2, 1)  # coefficients of F ascending
centers = [(3266, 0), (-622, -403), (-622, 403), (-11, -747), (-11, 747)]
centers = [(Q(a,1000),Q(b,1000)) for a,b in centers]
r = Q(1,100)

def plus(z,w):
    return (z[0]+w[0],z[1]+w[1])

def mult(z,w):
    return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])

def scal(a,z):
    return (a*z[0],a*z[1])

def norm1(z):
    return abs(z[0])+abs(z[1])

def norm_inf(z):
    return max(abs(z[0]),abs(z[1]))

def sup_dist(z,w):
    return norm_inf(plus(z,scal(-1,w)))

for i, center in enumerate(centers):
    powers = [(Q(1),Q(0))]
    for _ in range(5):
        powers.append(mult(powers[-1],center))
    H=[]
    for k in range(6):
        v=(Q(0),Q(0))
        for j in range(k,6):
            v=plus(v,scal(F[j]*comb(j,k),powers[j-k]))
        H.append(v)
    left=norm1(H[0])+sum(norm1(H[j])*r**j for j in range(2,6))
    right=r*norm_inf(H[1])
    assert left<right
    if i==0:
        assert center[1]==0 and 3<center[0]-r<center[0]+r<Q(7,2)
    else:
        assert center[0]**2+center[1]**2<(Q(4,5)-r)**2
    for prior in centers[:i]:
        assert sup_dist(center,prior)>Q(1,2)+2*r
    assert sup_dist(center,(Q(1),Q(0)))>Q(1,2)+r
    print("ROUCHE",i, "L*10^6 ceil", -((-left*10**6)//1),
                       "R*10^6 floor", (right*10**6)//1)

assert 3*Q(4,5)**5+Q(4,5)**4+Q(4,5)**2+Q(4,5)+1<4
assert 512*Q(4,5)**60<Q(1,1000)
assert (7+Q(49,4)+1)*Q(1,1000)<Q(1,40)
assert 2*Q(101,1000)**2<Q(1,40)

c=[3,10,33,108,353,1153]
for n in range(6,62):
    c.append(3*c[n-1]+c[n-2]-c[n-4]-c[n-5]-c[n-6])
for n in range(60):
    D=c[n+1]**2-c[n]*c[n+2]
    assert 0<D<c[n], (n,D)
print("FLOOR VERIFIED", 0, 59, "last coefficient", c[61])
