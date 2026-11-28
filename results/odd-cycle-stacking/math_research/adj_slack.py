from adjacent_check import *
import re
def slackinst(c,d):
 z=instance(c);pat=r'\(assert \(>= \(\+ p q\) \(\- \(\* 5 h\) ([456])\)\)\)'
 z,n=re.subn(pat,lambda m:f'(assert (>= (+ (* {d} (+ p q)) (ite (<= p q) p q)) (* {d} (- (* 5 h) {m[1]}))))',z);assert n==1;return z
if __name__=='__main__':
 for d in [2,3,4,8,16]:
  print('denom',d)
  for c in ['M','one-low','one-half','one-full','two-low','two-half','two-large']:
   z=slackinst(c,d);r=query(z).strip();print(c,r,query(z+'(get-value (h u v p q))') if r=='sat' else '')
