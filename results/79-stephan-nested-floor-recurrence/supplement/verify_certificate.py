#!/usr/bin/env python3
"""Exact certificate for minimal affine order 14 at m=13."""
from math import isqrt
from pathlib import Path
import sys

M=13
U=842401
V=233640
SEEDS=((25,7,1),(90,25,2),(155,43,1),(2989,829,1),
       (18446,5116,1),(355666,98644,1),(2194919,608761,1))
FIRST28=(2,7,12,230,1419,27359,168840,3255482,11673007,20090532,
         387374990,2390604459,46094368319,284461840080,5484842454962,
         19666705410007,33848568365052,652650157772150,
         4027695173601099,77659883932430879,479261877090165720,
         9240873537801502442,33134504608178811007,57028135678556119572,
         1099586291114446359710,6785868883871088063339,
         130841527769081315303039,807461369044980923417760)
DET=2119512121295939224226575774791076485869828864343113275960612708417536000000000000000000


def step(x,y,t):
    return U*x+M*V*y,V*x+U*y,t


def exhaustive_seed_bounds():
    assert U*U-M*V*V==1 and U%M==1 and U>1 and V>0
    reduced=[]
    for t in (1,2):
        D=M*t-1
        stop=isqrt(V*V*M*D)
        for x in range(M-1,stop+1,M):
            y2,r=divmod(x*x+D,M)
            assert r==0
            y=isqrt(y2)
            if y*y==y2:
                reduced.append((x,y,t))
    assert tuple(sorted(reduced))==SEEDS
    after=SEEDS[1:]+(step(*SEEDS[0]),)
    for (x,y,u),(X,Y,v) in zip(SEEDS,after):
        assert x<X and y<Y
    assert all(x>=2*M-1 for x,y,t in SEEDS if t==2)


def series(length):
    row=SEEDS
    A=[]
    while len(A)<length:
        A.extend((x+1)//M for x,y,t in row)
        row=tuple(step(*P) for P in row)
    return A[:length]


def determine(A):
    # Bareiss fraction-free elimination over the exact integers.
    A=[list(r) for r in A]
    n=len(A)
    sign=previous=1
    for p in range(n-1):
        if A[p][p]==0:
            row=next((i for i in range(p+1,n) if A[i][p]),None)
            if row is None:
                return 0
            A[p],A[row]=A[row],A[p]
            sign=-sign
        z=A[p][p]
        for i in range(p+1,n):
            for j in range(p+1,n):
                value,remainder=divmod(z*A[i][j]-A[i][p]*A[p][j],previous)
                assert remainder==0
                A[i][j]=value
            A[i][p]=0
        previous=z
    return sign*A[-1][-1]


def hankel(stride):
    A=series(26*stride+2)
    d=[y-x for x,y in zip(A,A[1:])]
    return determine([[d[stride*(i+j)] for j in range(14)] for i in range(14)])


def main():
    exhaustive_seed_bounds()
    A=series(28)
    assert tuple(A)==FIRST28
    for n in A:
        y=isqrt(M*n*n)
        assert n+isqrt(M*n*n*y*y)==M*n*n
    assert hankel(1)==DET and DET%101==9
    print("Verified all seven reduced seeds, the ordered terms, and nonzero Hankel determinant.")
    if '--giant' in sys.argv or '--write-giant' in sys.argv:
        if hasattr(sys,'set_int_max_str_digits'):
            sys.set_int_max_str_digits(0)
        d=hankel(71)
        p=Path(__file__).with_name('giant_determinant.txt')
        if '--write-giant' in sys.argv:
            p.write_text(str(d)+'\n')
        assert p.read_text().strip()==str(d)
        assert len(str(abs(d)))==6190 and d%101==58
        print("Verified the 6,190-digit independent strided determinant.")


if __name__=='__main__':
    main()
