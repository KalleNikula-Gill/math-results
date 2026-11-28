def table(n):
 H=2**(n-1);S=5*H-3;out=[]
 for d in range(6):
  A=n-d;C=n+1+d
  E,l,r,B,U=min((13*(2**l+2**r)+3*2**max(l,r)+8*(2**(A-l)+2**(C-r)),l,r,13*(2**l+2**r)+3*2**max(l,r),8*(2**(A-l)+2**(C-r)))for l in range(1,A)for r in range(1,C)if 13*(2**l+2**r)+3*2**max(l,r)+4<2**n/8)
  # losing requires off-site K≥H/2 even if reserve-center differs from final j.
  # maximum P<8*2**A, hence K≥ S-8*2**A.
  lower=max(H//2,S-8*2**A)
  out.append((n,d,l,r,B,U,E,lower,5*E+24))
  if n>=21: assert 5*E+24<lower
 return out
if __name__=='__main__':
 for n in [21,22]:
  for row in table(n):print(*row)
