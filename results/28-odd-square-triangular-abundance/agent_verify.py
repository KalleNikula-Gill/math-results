"""Exact integer certificate for abundant odd-index square triangular terms."""
from math import isqrt, lcm, prod
from fractions import Fraction

small_index=135135
small_primes=(5,7,13,23,29,31,41,53,71,79,109,127,181,197,199,239,269,271,
              313,353,389,461,463,521,599,631,701,911)
small_bounds=(3,3,7,11,5,15,5,27,35,13,55,63,91,9,9,7,15,135,
              39,11,39,231,231,65,13,315,351,455)
simple_primes=(5,7,13,23,29,31,37,47,53,61,71,79,101,103,109)
simple_bounds=tuple((p+1)//2 if p%8==5 else (p-1)//2 for p in simple_primes)
simple_index=lcm(*simple_bounds)

def U(n,m):
    a,b=0,1
    for _ in range(n):
        a,b=b,(6*b-a)%m
    return a

def Ufast(n,m):
    # Work in (Z/mZ)[t]/(t^2-2). Coefficient b in (3+2t)^n
    # is 2*U_n (by the defining recurrence, or conjugation).
    def mult(u,v):
        a,b=u;c,d=v
        return ((a*c+2*b*d)%m,(a*d+b*c)%m)
    ans,x=(1,0),(3,2)
    while n:
        if n%2:ans=mult(ans,x)
        x=mult(x,x);n//=2
    return ans[1]*pow(2,-1,m)%m

def run(n,ps,bs,exps=()):
    if not exps:exps=(1,)*len(ps)
    assert len(set(ps))==len(ps)==len(bs)==len(exps) and n>=3 and n%2
    assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in ps)
    assert all(n%b==0 and U(b,p)==0 for b,p in zip(bs,ps))
    M=prod(p**e for p,e in zip(ps,exps))
    assert Ufast(n,M)==0
    if n<=1000000: assert U(n,M)==0
    D=M*M
    S=prod(sum(p**i for i in range(2*e+1)) for p,e in zip(ps,exps))
    assert S>2*D
    print(n,'ps',ps,'exponents in U lower bound',exps)
    print('M =',M,'D =',D,'sigma(D) =',S,'margin =',S-2*D)
    rat=Fraction(S,D)
    print('exact lower ratio',rat,'approx',float(rat))

if __name__=='__main__':
    promoted=(5,7,13,23,29,31,41,53,71,109,127,149,151,197,199,239,269,271,349,353,461,463,631,751,991)
    ranks=(3,3,7,11,5,15,5,27,35,55,63,75,75,9,9,7,15,135,175,11,231,231,315,75,495)
    exps=(3,2,2,1,1,2)+(1,)*(len(promoted)-6)
    run(51975,promoted,ranks,exps)
    compact=(5,7,13,23,29,31,37,41,47,53,61,71,79)
    compact_bounds=(3,3,7,11,5,15,19,5,23,27,31,35,13)
    run(lcm(*compact_bounds),compact,compact_bounds)
    upper=prod(Fraction(p,p-1) for p in compact[:-1])
    assert upper<2
    print("Universal abundance upper bound with at most 12 prime factors:", upper, float(upper))
    with open('COUNTEREXAMPLE.txt') as fp: supplied=fp.read().strip()
    assert len(supplied)==79578 and supplied.isdecimal()
    import sys
    sys.set_int_max_str_digits(0)
    def exact_integer_U(n):
        a,b=0,1
        for _ in range(n):a,b=b,6*b-a
        return a
    u=exact_integer_U(51975)
    assert str(u*u)==supplied
    print("Full supplied decimal is the square of the exact recurrence term, digits",len(supplied))
    run(small_index,small_primes,small_bounds)
    run(simple_index,simple_primes,simple_bounds)
