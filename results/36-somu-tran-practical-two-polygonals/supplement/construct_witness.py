"""Construct a representation for any positive n and any of the six s."""
from functools import cache
from verify import BASES,ALPHA,digit_table,modular_window,polygonal,practical,sigma

@cache
def table(odd):
    return tuple(digit_table(odd))

@cache
def bridge(s,m):
    return modular_window(s,m)

def local_pair(s,n,m,start_a,start_b,P):
    """Find the CRT lift of the prescribed residues by an exact short scan."""
    period=m*(2 if s%2 else 1)
    residues={polygonal(s,x)%m:x for x in range(start_a,period,P)}
    for y in range(start_b,period,P):
        x=residues.get((n-polygonal(s,y))%m)
        if x is not None:return x,y
    raise AssertionError("missing base pair")

def ladder(s,n,M,k,m):
    D=s-2
    t=(8*D*n+2*(D-2)**2)%17
    a,b,U,V=table(bool(s%2))[t]
    inv=pow(2*D,-1,17)
    x0,y0=((a+D-2)*inv)%17,((b+D-2)*inv)%17
    mod=17*M
    x,y=local_pair(s,n,mod,x0,y0,17)
    steps={(a*i+b*j)%17:(i,j) for i in range(U+1) for j in range(V+1)
           if not s%2 or (i+j)%2==0}
    for _ in range(k-1):
        delta=n-polygonal(s,x)-polygonal(s,y)
        assert delta%mod==0
        i,j=steps[(2*(delta//mod))%17]
        x+=mod*i;y+=mod*j;mod*=17
    assert mod==m
    return certified_return(s,n,x,y,m)

def certified_return(s,n,x,y,m):
    r=n-polygonal(s,x)-polygonal(s,y)
    if m:
        assert r%m==0 and 1<=r//m<=sigma(m)+1 and practical(m)
    else:
        assert practical(r)
    return r,x,y,m

def represent(s,n):
    """Return (r,x,y,m). If m>0 then r/m<=sigma(m)+1 certifies practicality."""
    if s not in BASES or n<1:raise ValueError("need s in {4,5,6,7,8,10}, n>=1")
    alpha=ALPHA[s]
    for M in BASES[s]:
        m=M*17**2;k=2
        while alpha*(m*17)**2<=n:
            k+=1;m*=17
        if alpha*m*m<=n<=2*m*m:return ladder(s,n,M,k,m)
    for M in BASES[s]:
        for m in (M,17*M):
            lo,hi,b=bridge(s,m)
            if lo<=n<=hi:
                vals={polygonal(s,x)%m:x for x in range(b+1)}
                for y in range(b+1):
                    x=vals.get((n-polygonal(s,y))%m)
                    if x is not None:return certified_return(s,n,x,y,m)
    u=0;ps=[]
    while polygonal(s,u)<n:
        ps.append(polygonal(s,u));u+=1
    for x,p in enumerate(ps):
        for y in range(x+1):
            r=n-p-ps[y]
            if r<=0:break
            if practical(r):return certified_return(s,n,x,y,0)
    raise AssertionError("no representation")

if __name__=="__main__":
    import sys
    s,n=map(int,sys.argv[1:]);r,x,y,m=represent(s,n)
    print(f"{n} = {r} + P_{s}({x}) + P_{s}({y})")
    if m:print(f"Practical certificate: m={m}, multiplier={r//m}, sigma(m)+1={sigma(m)+1}")
