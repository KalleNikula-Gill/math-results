"""Exact certificate for n=51975; optional --write outputs the decimal integer."""
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import sys

N=51975
F=[(5,3),(7,2),(13,2),(23,1),(29,1),(31,2),(41,1),(53,1),
   (71,1),(109,1),(127,1),(149,1),(151,1),(197,1),(199,1),
   (239,1),(269,1),(271,1),(349,1),(353,1),(461,1),(463,1),
   (631,1),(751,1),(991,1)]

def matmul(A,B,m):
    return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2))%m for i in range(2) for j in range(2))

def U_mod(n,m):
    A=(1,0,0,1);B=(6,-1,1,0)
    while n:
        if n&1:A=matmul(A,B,m)
        B=matmul(B,B,m)
        n//=2
    return A[2]

def qm(A,B):
    a,b=A;c,d=B
    return a*c+2*b*d,a*d+b*c

assert N%2==1
assert len(F)==len({p for p,e in F})
for p,e in F:
    assert p>1 and all(p%d for d in range(2,isqrt(p)+1))
    assert U_mod(N,p**e)==0

D=prod(p**(2*e) for p,e in F)
SD=prod(sum(p**j for j in range(2*e+1)) for p,e in F)
assert SD>2*D
print("index =",N,"; distinct certified primes =",len(F))
print("divisor D =",D)
print("sigma(D) - 2D =",SD-2*D)
A=(1,0);B=(3,2);n=N
while n:
    if n&1:A=qm(A,B)
    B=qm(B,B)
    n//=2
v,b=A
assert b%2==0 and v%2==1 and v*v-2*b*b==1
u=b//2
q=u*u
j=(v-1)//2
assert q==j*(j+1)//2 and q%D==0
sys.set_int_max_str_digits(0)
data=f"{q}\n".encode()
p=Path(__file__).with_name("COUNTEREXAMPLE.txt")
if "--write" in sys.argv:p.write_bytes(data)
assert p.read_bytes()==data
assert len(data.rstrip())==79578
print("decimal digits =",len(data.rstrip()),"; SHA-256 including newline =",sha256(data).hexdigest())
