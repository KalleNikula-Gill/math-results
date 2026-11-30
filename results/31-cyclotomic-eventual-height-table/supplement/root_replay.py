"""Realize every reported extremal cell at actual primes; standard Python only."""
from math import isqrt
from pathlib import Path
from fractions import Fraction
import re
import csv
import sys

EXPECTED={
    13:[7,7,7,8,8,7,7,8,8,7,7,7],
    17:[9,9,9,10,10,9,10,9,9,10,9,10,10,9,9,9],
    19:[10,10,10,12,11,9,11,11,10,10,11,11,9,11,12,10,10,10],
    23:[12,12,12,14,14,11,13,11,14,13,12,12,13,14,11,13,11,14,14,12,12,12],
}
def prime(x):
    if x%2==0:return x==2
    return x>=3 and all(x%d for d in range(3,isqrt(x)+1,2))

def coefficient_events(p,q,t,U):
    N=p*q
    qi=pow(q,-1,p)
    def S(n):return n>=0 and (qi*n%p)*q<=n
    for m in range(p):
        for eta in (0,1):
            j=(U-t*(m+q*eta))%N
            b=int(S(j))-int(S(j-1))
            if b:
                yield j, b*(-1 if eta else 1)

def direct_coefficient(p,q,r,K):
    t=pow(r,-1,p*q)
    U=K*t%(p*q)
    return sum(s for j,s in coefficient_events(p,q,t,U) if r*j<=K)

def prime_in_residue(a,step,lower):
    n=lower+((a-lower)%step)
    while not prime(n):n+=step
    return n

def sample(p,res,expect,y,x,a,v0,sgn):
    bound={13:3718,17:8670,19:12274,23:22218}[p]
    q=prime_in_residue(res,p,bound+1)
    u,w=round(q*x)%q,round(q*y)%q
    assert 0<w<q
    t=a+p*((w-a*pow(p,-1,q))%q)
    U=(u*p+v0*q)%(p*q)
    val=0
    best=0
    target=None
    for j,s in sorted(coefficient_events(p,q,t,U)):
        val+=s
        best=max(best,abs(val))
        if val==sgn and target is None:
            target=j
    assert expect==best and target is not None and best==abs(sgn),(p,res,best,expect)
    r=prime_in_residue(pow(t,-1,p*q),p*q,p*q+1)
    K=target*r+r*(U-target)%(p*q)
    assert direct_coefficient(p,q,r,K)==sgn
    assert K<=(p-1)*(q-1)*(r-1)
    return p,res,q,r,p*q*r,K,sgn

if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['p','q modulo p','prime q','prime r','p*q*r','coefficient exponent','coefficient'])
    root=Path(__file__).parent
    pattern=re.compile(r"(\d+) (\d+) (\d+) (\d+) : (\d+/\d+) (\d+/\d+) a (\d+) v0 (\d+) s (\d+/\d+) value (-?\d+)")
    for p,expected in EXPECTED.items():
        lines=(root/f'WITNESSES-{p}.txt').read_text().splitlines()
        assert len(lines)==p-1
        for res,(expect,line) in enumerate(zip(expected,lines),1):
            m=pattern.fullmatch(line)
            assert m, line
            ps,rs,best,_,ys,xs,a,v0,ss,sgn=m.groups()
            assert (int(ps),int(rs),int(best))==(p,res,expect)
            out.writerow(sample(p,res,expect,Fraction(ys),Fraction(xs),int(a),int(v0),int(sgn)))
