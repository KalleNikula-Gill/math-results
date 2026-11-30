"""Standalone, exact Python verification of mixed Pratt/Pocklington/ECPP chains.
No randomized primality checks, no imported packages except stdlib.
Formats: {"n": "...", "trial": true} (n<=10^9);
{"n": "...", "pocklington": [[p_certificate,a],...]} (max powers inferred);
{"n": "...", "ecpp": [a,b,x,y,k,q_certificate]} (affine ring arithmetic).
"""
from math import gcd,isqrt
import json,sys
def pock_size(n,F):
 # BLS third-root refinement: if n composite, its prime factors (counting
 # multiplicity) are ≥F+1, so n=(aF+1)(bF+1) when F³>n.
 if F*F>n:return True
 if F**3<=n:return False
 R=(n-1)//F;s=R%F;ab=(R-s)//F;D=s*s-4*ab
 return D<0 or isqrt(D)**2!=D
def vfy(node):
 n=int(node['n'])
 assert n>=2
 if node.get("trial"):
  assert n<=10**9 and all(n%d for d in range(2,isqrt(n)+1))
 elif 'pocklington' in node:
  F=1;seen=set()
  for child,a in node['pocklington']:
   p=vfy(child);a=int(a)
   assert p not in seen and (n-1)%p==0
   seen.add(p);t=n-1
   while t%p==0:t//=p; F*=p
   assert pow(a,n-1,n)==1
   assert gcd(pow(a,(n-1)//p,n)-1,n)==1
  assert pock_size(n,F)
 elif 'ecpp' in node:
  a,b,x,y,k,child=node["ecpp"];a,b,x,y,k=map(int,(a,b,x,y,k));q=vfy(child)
  assert n&1 and n%3 and k>=1 and q<n and gcd(4*a*a*a+27*b*b,n)==1
  assert (y*y-x*x*x-a*x-b)%n==0
  X=isqrt(isqrt(n))
  if X**4<n:X+=1
  assert q>(X+1)**2
  def add(P,Q):
   if P is None:return Q
   if Q is None:return P
   x,y=P;z,w=Q
   if x==z:
    if (y+w)%n==0:return None
    assert y==w
    den=2*y;num=3*x*x+a
   else:den=z-x;num=w-y
   lam=num*pow(den,-1,n)%n
   x0=(lam*lam-x-z)%n;return x0,(lam*(x-x0)-y)%n
  def mult(s,P):
   Q=None
   while s:
    if s&1:Q=add(P,Q)
    s>>=1
    if s:P=add(P,P)
   return Q
  R=mult(k,(x%n,y%n));assert R is not None
  assert mult(q,R) is None
 else:raise AssertionError("unrecognized certificate type")
 return n
if __name__=="__main__":
 sys.set_int_max_str_digits(0)
 cert=json.load(open(sys.argv[1]));q=vfy(cert);print('VERIFIED prime, digits:',len(str(q)))
