"""Exact arithmetic in a certified finite-field model. No nonstandard modules."""
from math import isqrt,gcd
from random import Random

def ps(n):
    a=[]
    for p in range(2,isqrt(n)+1):
        if p>isqrt(n):break
        if n%p==0:
            a.append(p)
            while n%p==0:n//=p
    if n>1:a.append(n)
    return a

class Field:
    def __init__(self,p,e,param=None):
        assert p>1 and all(p%d for d in range(2,isqrt(p)+1))
        self.p,self.e,self.q=p,e,p**e
        q=self.q;M=q-1;self.M=M
        F=ps(M);self.rad=1
        for r in F:self.rad*=r
        if e==1:
            if param is None:
                param=next(g for g in range(2,p) if all(pow(g,M//r,p)!=1 for r in F))
            assert 2<=param<p
            arr,logs=self._cycle(lambda a:a*param%p)
            if arr is None:raise ValueError('generator does not enumerate every nonzero value')
            self.add=lambda a,b:(a+b)%p
        else:
            if p==2:self.add=lambda a,b:a^b
            else:
                def add(a,b):
                    out=0;w=1
                    while a or b:
                        a,x=divmod(a,p);b,y=divmod(b,p)
                        out+=(x+y)%p*w;w*=p
                    return out
                self.add=add
            # Candidate encodes the low coefficients of the monic polynomial
            # X^e+sum_j coeff_j X^j. Its class X is the candidate generator.
            fixed=param is not None
            R=Random(760430+q)
            while True:
                if param is None:param=R.randrange(1,q)
                if not (0<param<q and param%p):
                    if fixed:raise ValueError('invalid monic candidate')
                    param=None;continue
                red=[]
                for u in range(p):
                    j=param;c=0;z=1
                    for h in range(e):
                        j,r=divmod(j,p);c+=(-u*r)%p*z;z*=p
                    red.append(c)
                D=q//p
                arr,logs=self._cycle(lambda a:self.add((a%D)*p,red[a//D]))
                if arr is not None:break
                if fixed:raise ValueError('monic candidate fails exact field certification')
                param=None
        self.param=param
        self.exp=arr;self.log=logs
        self.isprim=[False]*q
        for j,v in enumerate(arr):self.isprim[v]=(gcd(j,M)==1)

    def _cycle(self,f):
        M=self.M;L=[-1]*(M+1);E=[];x=1
        for j in range(M):
            if x==0 or L[x]!=-1:return None,None
            E.append(x);L[x]=j;x=f(x)
        if x!=1:return None,None
        return E,L
