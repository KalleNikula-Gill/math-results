"""Independently verify finite coverage, exact small differences, and primorial constants."""
from pathlib import Path
from fractions import Fraction as F
from math import prod, isqrt
from hashlib import sha256

def isprime(n):
    return n>1 and all(n%j for j in range(2,isqrt(n)+1))
def primerange(a,b):
    return (p for p in range(a,b) if isprime(p))
def factorint(n):
    out=[]
    for p in primerange(2,n+1):
        if n%p==0:out.append(p)
    return out


read=lambda f:Path(f).read_text().splitlines()
small={}
for line in read("cycles_500.log"):
    if not line or not line[0].isdigit():continue
    p,kind,answer,count,label,data=line.split()
    if kind!="diff":continue
    p=int(p); a=list(map(int,data.split(",")))
    assert answer=="yes" and label=="cycle" and isprime(p) and p not in small
    assert len(a)==len(set(a))==(p-1)//2
    assert all(0<x<p and pow(x,(p-1)//2,p)==1 for x in a)
    E=[(p-1)//l for l in factorint(p-1)]
    for x,y in zip(a,a[1:]+a[:1]):
        z=(x-y)%p;assert z and all(pow(z,e,p)!=1 for e in E)
    small[p]=True
assert set(small)==set(primerange(17,501))
one={int(r.split()[0]) for r in read("undirected_hard_50m.tsv") if int(r.split()[0])%4==1}
three={int(r.split()[0]) for r in read("directed_hard_50m_v2.tsv")}
assert sorted(three)==[int(x) for x in read("directed_hard_independent_primes.txt")]
def verify_map(whole,tag,files):
    required={p for p in whole if p>500};assert whole-required<=set(small)
    S={}
    for i in range(files):
        A=read(f"{tag}_cert_{i}_of_{files}.log")
        assert A[-1]==f"DONE {i}/{files} processed {len(A)-1} failed 0"
        for line in A[:-1]:
            a,k,b=line.split();a=int(a);b=int(b)
            assert a in required and k==tag and a not in S and 0<b<2**64
            S[a]=b
    assert set(S)==required
    h=sha256("".join(f"{x} {S[x]}\n" for x in sorted(S)).encode()).hexdigest()
    print(tag, "all sieve exceptions",len(whole), "exact larger:",len(S),
          "largest",max(whole),"checksum SHA256",h)
verify_map(one,"diff1",4)
verify_map(three,"diff3",8)
R=list(primerange(2,32))
for k,minR,minphi in [(8,0,F(171,1000)),(9,14900,F(163,1000)),(10,80000,F(1579,10000))]:
    P=prod(R[:k]);U=prod(x-1 for x in R[:k])
    assert F(U,P)>minphi
    assert not minR or minR*minR<P
p11=prod(R[:11]);f11=prod(x-1 for x in R[:11])
assert F(18*2**11*p11,f11)**2<p11
assert 1-sum(F(1,r) for r in R[2:8])>F(37,100)
assert 1-sum(F(1,r) for r in R[2:9])>F(32,100)
print("Exact explicit small difference cycles:",len(small))
print("Primorial/rational constants verified, independent directed lists agree")

# Constants evaluated at the smallest R in each row. All relevant normalized
# quantities are monotone in R, as described in the proof.
def row(R0,k,scap,etalo,dfloor,cmin,umax,Bmax,m2):
    M=prod(R[:k]);phi=prod(p-1 for p in R[:k]);L=2**k
    dd=F(phi,M);rr=F(1,R0)
    if m2:
        mu=(1-sum(F(1,p) for p in R[2:k]))/3
        h=4*(F(k-3,1)/(1-sum(F(1,p) for p in R[2:k]))+2)
        assert (1+F(1,R0**2-1))*(rr+(h-1)*(1+rr))+rr <=scap
    else:
        mu=dd
        assert (1+F(1,R0**2-1))*(rr+(L-1)*(1+rr))+rr <=scap
    assert mu*(1-rr**2)>=etalo
    assert dd/2*(1-(L-2)*rr-(L-1)*rr**2)-rr**2/2>=dfloor
    assert F(1,2)-rr**2/2-4*scap*rr>=cmin
    assert (4*scap*rr+3*rr**2)/etalo<=umax
    assert F(scap**2,2)/(cmin-umax)**2 < Bmax
    assert dfloor*R0*R0 > 4*(scap*R0+1)+2*Bmax
row(7000,8,64,F(12,100),F(80,1000),F(460,1000),F(310,1000),100000,True)
row(14900,9,84,F(10,100),F(75,1000),F(470,1000),F(230,1000),100000,True)
row(80000,10,1024,F(157,1000),F(77,1000),F(448,1000),F(327,1000),35*1024**2,False)
print("Directed cutoff table inequalities independently checked as fractions")
