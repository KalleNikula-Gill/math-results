"""Exact finite gap check; standard library only."""
from math import isqrt

def primes_upto(B):
 a=bytearray(b'\1')*(B+1);a[:2]=b'\0\0'
 for d in range(2,isqrt(B)+1):
  if a[d]:a[d*d:B+1:d]=b'\0'*((B-d*d)//d+1)
 return [i for i in range(5,B+1) if a[i]]
def finite(cut=4096):
 P=primes_upto(230000)
 A=[p for p in P if p%3==1];B=[p for p in P if p%3==2]
 assert len(A)>=cut and len(B)>=cut
 L=2;E=F=1;fail=[]
 for n in range(1,cut):
  E*=A[n-1];F*=B[n-1]
  if n==1:continue
  L*=P[n-2]
  U=min(4*E,(4 if n&1 else 2)*F)
  if U>=L*(L-1):fail.append(n);print(n,'L',L,'U',U)
 print('Unchecked by product gap:',fail)
 return fail
if __name__=='__main__': assert finite()==[2]
