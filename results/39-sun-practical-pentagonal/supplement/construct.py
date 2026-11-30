from math import isqrt

def root(n, m):
    """Choose the smallest signed/half-period representative of a root modulo 8m."""
    assert m >= 1 and m & (m-1) == 0
    A=24*n+1; r=1; mod=8
    while mod<8*m:
        if (r*r-A)%(2*mod):
            r+=mod//2
        mod*=2
        assert (r*r-A)%mod==0
    r%=4*m
    r=min(r,4*m-r)
    assert 0<r<2*m and (r*r-A)%(8*m)==0
    return r

def construct(n):
    assert n>0
    m=1
    while 3*n>=8*m*m:
        m*=2
    assert 2*m*m<=3*n<8*m*m
    A=24*n+1
    if n<=2*m*m:
        z=root(n,m)
        y=z if z%3 else 4*m-z
    else:
        z=root(n,2*m)
        if z%3:
            y=z; m*=2
        elif (8*m-z)**2<A:
            y=8*m-z; m*=2
        else:
            y=4*m-z
    assert y%2 and y%3 and y*y<A
    x=((y if y%6==5 else -y)+1)//6
    p=x*(3*x-1)//2
    q=n-p
    assert 1<=q//m<=2*m and q%m==0 and p==(y*y-1)//24
    return (q,x,m,q//m) # q=m * t, practical by 1 <= t <= 2m

if __name__=='__main__':
    for n in range(1,20001):construct(n)
    print("verified n=1..20000")
    for n in (10**50+1, 10**100+123456789, 10**200+1):
        print("n =",n)
        print("practical remainder, signed index, practical power of 2, multiplier")
        print(*construct(n),sep='\n')
