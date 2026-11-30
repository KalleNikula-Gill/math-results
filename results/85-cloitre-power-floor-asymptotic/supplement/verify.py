#!/usr/bin/env python3
"""Exact rational rounding for giant A065560 counterexamples."""
from hashlib import sha256
import sys


def check(b):
    if not b:
        raise ArithmeticError("certificate condition failed")


def scaled_log(m, scale):
    """Strict integer bounds lo < scale*log((m+1)/(m-1)) < hi."""
    check(m>=3 and scale>0)
    a = (2*scale)//m
    step = m*m
    total,j = 0,0
    while a >= 2*j+1:
        total += a//(2*j+1)
        j += 1
        a //= step
    # j included terms, each lost less than 1 by flooring; the first
    # omitted exact term is <1 and its tail <=1/(1-m^-2)<2.
    return total,total+j+2,j


def counterexample(D):
    n=10**D
    check(D>=100)
    S=10**(D+60)
    SR=10**(3*D+60)
    a,b,J=scaled_log(3,S)
    c,d,K=scaled_log(9,S)
    e,f,H=scaled_log(2*n+1,SR)
    check(e>0 and SR==S*n*n)
    # Lower and upper bounds for L=log(n)/log(1+1/n).
    low=D*(3*a+c)*n*n
    high=D*(3*b+d)*n*n
    q=low//f      # floor(L), checked against upper endpoint
    k=q+1
    check(high < k*e)
    # Fractional part of L > (low-q*f)/f > 2/(n+2).
    fraction_low=low-q*f
    check(fraction_low*(n+2)>2*f)
    # Quantitative lower/upper outwards rounding for display only.
    digits=10**12
    frac0=fraction_low*digits//f
    frac1=((high-q*e)*digits+e-1)//e
    # Since log(1+1/n)>1/(n+1), k < (n+1) log n + 1.
    # Also check 2 < log 10 < 3. The analytic proof uses the
    # standard lower bound p_n>n(log n+log log n-1), not direct enumeration.
    check(3*a+c>2*S and 3*b+d<3*S)
    check(2*D>81 and n>3*D+1)
    value=str(k)
    print(f"n=10^{D}, least k has {len(value)} digits; series terms {J},{K},{H}.")
    print(f"Fractional part of L lies strictly between {frac0}/{digits} and {frac1}/{digits}.")
    if len(value)<=1000:
        print(f"k={value}")
    else:
        print(f"k prefix/suffix {value[:24]} ... {value[-24:]}; SHA-256 {sha256(value.encode()).hexdigest()}.")
    print("Exact crossing certified; giant nth-prime comparison follows from the analytical bound.")


if __name__=='__main__':
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    for D in map(int,sys.argv[1:] or ['100','1000','10000']):
        counterexample(D)
