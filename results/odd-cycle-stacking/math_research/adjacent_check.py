# Exhausts entire integer regions for the purse budget sublemma. No internet. Local libz3 via ctypes.
from smtcheck import query
def affine(h=0,u=0,v=0,k=0):
 return '(+ '+' '.join([str(k)]+[f'(* {c} {x})' for c,x in [(h,'h'),(u,'u'),(v,'v')] if c])+')'
a=affine
O=a();H=a(1);U=a(0,1);V=a(0,0,1);TWO=a(2)
# Cases: midpoint alone; one occupied arm (outermost weight V); two occupied arms (U≥V).
def instance(c):
 K=[];G=[];restrict=[]
 if c=='M':
  bound=4;K=[(TWO,O),(O,TWO),(TWO,TWO)];G=[(a(4,k=-2),O,2),(O,a(4,k=-2),2)]
 elif c in ['one-low','one-half','one-full']:
  bound=5;restrict=['(>= v 2)','(not (= (mod v 3) 0))']
  if c=='one-low':
   restrict+=['(<= (* 4 v) h)'];K=[(O,a(2,v=-1)),(a(2,k=-1),a(v=2,k=-1)),(TWO,a(2,v=-1))];G=[(a(4,k=-2),a(v=2,k=-2),1),(O,a(4,v=-1,k=-2),2)]
  if c=='one-half':
   restrict+=['(= (* 2 v) h)'];K=[(O,a(2,v=-1)),(a(2,k=-1),a(1,k=-1)),(a(3,k=-1),a(1,k=-1)),(O,a(2,v=1))]
  if c=='one-full':
   restrict+=['(= v h)'];K=[(O,H),(O,TWO),(H,H)]
 else:
  bound=6;restrict=['(>= u v)','(>= v 2)','(not (= (mod u 3) 0))','(not (= (mod v 3) 0))']
  if c=='two-low':restrict+=['(<= (* 4 u) h)']
  elif c=='two-half':restrict+=['(= (* 2 u) h)']
  elif c=='two-large':restrict+=['(= u h)','(<= (* 2 v) h)']
  else:raise ValueError(c)
  K=[(a(2,u=-1),a(2,v=-1)),(a(u=2,k=-1),a(2,v=-1,k=-1)),(a(2,u=-1,k=-1),a(v=2,k=-1))]
  G=[(a(4,u=-1,k=-2),a(v=2,k=-2),1),(a(u=2,k=-2),a(4,v=-1,k=-2),1)]
  if c=='two-large':K+=[(a(1,k=-1),a(v=2,k=-1)),(a(2,k=-1),a(v=2,k=-1)),(H,a(1,v=-1))]
 b='(set-logic QF_LIA)\n'+''.join(f'(declare-const {x} Int)\n' for x in 'huvpq')
 C=['(>= h 16)','(not (= (mod h 3) 0))',f'(>= (+ p q) (- (* 5 h) {bound}))','(>= p 2)','(>= q 2)']+restrict
 def aff(l,r,margin):
  return f'(>= (+ p (* 2 q)) (+ {l} (* 2 {r}) {margin})) (>= (+ (* 2 p) q) (+ (* 2 {l}) {r} {margin}))'
 for l,r in K:C+=[f'(not (and (= (mod (- p q {l} (- {r})) 3) 0) '+aff(l,r,0)+'))']
 for l,r,s in G:C+=['(not (and '+aff(l,r,s)+'))']
 return b+''.join('(assert '+v+')\n' for v in C)+'(check-sat)\n'
if __name__=='__main__':
 for c in ['M','one-low','one-half','one-full','two-low','two-half','two-large']:
  r=query(instance(c));print(c,r.strip());assert r.strip()=='unsat'
