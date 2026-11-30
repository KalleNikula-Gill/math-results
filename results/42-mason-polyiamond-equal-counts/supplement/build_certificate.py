"""Turn the discovered sparse relation into an explicit independent certificate."""
import re,json,ast,sys
from verify_pieces import geometry,dual_count,h
from collections import Counter
from math import prod,gcd
import subprocess
from decimal import Decimal,localcontext
from fractions import Fraction as Q

def read(log):
    raw=open(log).read().splitlines()
    j=next(i for i,x in enumerate(raw) if "LINEAR COLLISION" in x)
    rows=[]
    for l in raw[j+1:]:
        k,dat,coords=l.split(" ",2)[0],l.split(") ",1)[0].split(" ",1)[1]+")",l.split(") ",1)[1]
        n,e,v,T=ast.literal_eval(dat)
        S=ast.literal_eval(coords)
        assert len(S)==n
        rows.append(dict(coeff=int(k),n=n,e=e,v=v,T=T,triangles=S))
    return rows

def factor(qs):
    s=subprocess.run(["factor"],input="".join(f"{n}\n" for n in qs),text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(s)==len(qs)
    fs=[]
    for n,l in zip(qs,s):
        a,b=l.split(":");p=tuple(map(int,b.split()));assert int(a)==n and prod(p)==n
        fs.append(p)
    return fs

def setup(rows):
    F=factor([a["T"] for a in rows])
    for a,f in zip(rows,F):a["T_factors"]=f
    return rows

def ln_unit_bounds(y,J=58):
    assert 1<=y<=2
    z=(y-1)/(y+1)
    z2=z*z
    out=Q(0)
    for j in range(J):
        out+=2*z/(2*j+1);z*=z2
    return out,out+2*z/((2*J+1)*(1-z2))

def ln_bounds(p):
    k=p.bit_length()-1
    a,b=ln_unit_bounds(Q(2))
    c,d=ln_unit_bounds(Q(p,2**k))
    return k*a+c,k*b+d

def decimal_certificate(C,approx,M=24):
    a,b=ln_bounds(10)
    x=y=Q(0)
    for p,e in C.items():
        lo,hi=ln_bounds(p)
        x+=e*lo;y+=e*hi
    lo,hi=x/b,y/a
    D=lo.numerator//lo.denominator
    assert hi<D+1
    shift=D+1-M
    with localcontext() as ctx:
        ctx.prec=80
        lead=int(Decimal(10)**(approx-shift))
    assert len(str(lead))==M
    _,h1=ln_bounds(lead)
    l2,_=ln_bounds(lead+1)
    assert x>h1+shift*b and y<l2+shift*a
    trailing_zeros=min(C.get(2,0),C.get(5,0))
    m=10**M
    tail=1
    for p,e in C.items():
        tail=tail*pow(p,e-(trailing_zeros if p in (2,5) else 0),m)%m
    assert tail%10
    return {"decimal_digits":D+1,"leading_24_digits":str(lead),"trailing_zeros":trailing_zeros,
            "last_24_digits_before_trailing_zeros":str(tail).zfill(M)}

def check(rows):
    factors={+1:Counter(),-1:Counter()}
    data={}
    assert gcd(*(abs(a["coeff"]) for a in rows))==1
    for a in rows:
        m,n,e,v,T,P=(a[k] for k in ("coeff","n","e","v","T","T_factors"))
        S=[tuple(p) for p in a["triangles"]]
        assert len(S)==n and geometry(S)==(e,3*n-2*e,v)
        assert dual_count(S)==T
        assert prod(P)==T and min(P)>=2
        assert m
        C=factors[1 if m>0 else -1]
        C[2]-=abs(m)*(n-1)
        for p in P:C[p]+=abs(m)
    assert all(factors[1][p]==factors[-1][p] for p in factors[1].keys()|factors[-1].keys())
    for sign in (+1,-1):
        n=r=v=0;last=None;k=0;t=0
        for a in rows:
            m=int(a["coeff"]*sign)
            if m<=0:continue
            S=tuple(map(tuple,a["triangles"]))
            l=min(S,key=lambda p:(h(p),p))[0]
            u=max(S,key=lambda p:(h(p),p))[0]
            n+=m*a["n"]+(m-1)*(3+(l-u)%2)
            if last is not None:n+=3+(l-last)%2
            last=u
            r+=m*(a["e"]-a["n"]+1);v+=m*a["v"];t+=m
        data[sign]={"unpad_area":n,"rank":r,"fully_surrounded_vertices":v,"blocks":t}
    N=max(a["unpad_area"] for a in data.values())
    for val in data.values():
        val["perimeter"]=N+2-2*val["rank"]
        val["padding"]=N-val["unpad_area"]
    assert data[1]["perimeter"]!=data[-1]["perimeter"] or data[1]["fully_surrounded_vertices"]!=data[-1]["fully_surrounded_vertices"]
    C=factors[1].copy();C[2]+=N-1
    C={p:e for p,e in sorted(C.items()) if e}
    assert min(C.values())>=1
    with localcontext() as ctx:
        ctx.prec=80
        log10=sum(Decimal(p).log10()*e for p,e in C.items())
    return {"area":N,"boards":data,"common_count_factorization":C,"log10_count_approx":str(log10),**decimal_certificate(C,log10)}

if __name__=="__main__":
    if sys.argv[1].endswith(".log"):
        rows=setup(read(sys.argv[1]))
        res=check(rows)
        out={"pieces":rows,"summary":res}
        if len(sys.argv)>=3:
            with open(sys.argv[2],"w") as f:json.dump(out,f,indent=2)
    else:
        a=json.load(open(sys.argv[1]))
        res=check(a["pieces"])
        assert json.loads(json.dumps(res))==a["summary"]
    print(json.dumps(res,indent=2))
