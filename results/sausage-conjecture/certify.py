from fractions import Fraction as Q
from math import comb

# For X in [0,3/5], the even Taylor section of (1+X)^(-d/2)
# is an upper bound, by the Lagrange remainder (derivative sign).
L = 40
T = {5: Q(15,8), 6: Q(32,15)}  # true T_6 = 32/(5*pi) < 32/15
for d in range(5,10):
    T[d+2]=T[d]*Q(d+2,d+1)

def moment(d,i,j):
    # E[U_i^(2j)] for density (d-i)u^(d-i-1)
    return Q(d-i,d-i+2*j)

def momentX(d,k,j):
    if k==1:
        return Q(1,2)**j*moment(d,1,j)
    if k==2:
        return moment(d,1,j)*sum(comb(j,i)*Q(1,3)**(j-i)*Q(4,15)**i*moment(d,2,i) for i in range(j+1))
    assert k==3
    return moment(d,1,j)*sum(
        comb(j,i)*Q(1,3)**(j-i)*moment(d,2,i)
        *sum(comb(i,l)*Q(1,6)**(i-l)*Q(1,10)**l*moment(d,3,l) for l in range(i+1))
        for i in range(j+1))

def floorfrac(x,m):
    return (m*x.numerator)//x.denominator

for d in range(5,12):
    row=[]
    for k in range(1,4):
        c=Q(1); z=c
        for j in range(1,L+1):
            c*=-Q(d+2*j-2,2*j)
            z+=c*momentX(d,k,j)
        slack=1-T[d]*z
        assert slack>0, (d,k)
        row.append(floorfrac(slack,10**6))
    print(d,*row)
