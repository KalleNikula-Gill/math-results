"""Sharper prime-grid thresholds for the recorded maximizing cells."""
from fractions import Fraction as F
from pathlib import Path

def frac(t): return t % 1

def limit(p,r,y,x):
    h=pow(r,-1,p)
    # If q exceeds every threshold, independent nearest-grid rounding
    # cannot cross any vertical breakpoint or affine x-wall.
    Y={F(j,p*d) for d in range(1,p) for j in range(p*d+1)}
    bounds=[F(1,2)/min(abs(z-y) for z in Y)]
    bounds.extend(F(1,2)/abs(x-z) for z in (0,1))
    for m in range(p):
        for c in (0,F(p-h,p)):
            z=frac(m*y+c)
            bounds.append(F(m+1,2)/abs(x-z))
    a=max(bounds)
    return a.numerator//a.denominator

if __name__=='__main__':
    for p in (13,17,19,23):
        src=Path(__file__).with_name(f'WITNESSES-{p}.txt')
        bounds=[]
        for line in src.read_text().splitlines():
            pp,r,H,n,sep,y,x,*_=line.split()
            assert int(pp)==p
            bounds.append(limit(p,int(r),F(y),F(x)))
        print(p,max(bounds),bounds)
