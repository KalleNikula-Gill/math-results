from adj_slack import *
def more(c,d):
 z=slackinst(c,d).split('(check-sat)')[0];o=a();h=a(1)
 if c=='M':K=[(a(3),o),(o,a(3))]
 elif c.startswith('one'):
  # Unknown extra R inner mass is all modeled: V is outermost R and W_R refunded.
  K=[(o,a(3,v=-1)),(a(3,k=-1),a(v=2,k=-1))]
 else:
  K=[(a(u=2,k=-1),a(3,v=-1,k=-1)),(a(3,u=-1,k=-1),a(v=2,k=-1))]
 for l,r in K:
  z+=f'(assert (not (and (= (mod (- p q {l} (- {r})) 3) 0) (>= (+ p (* 2 q)) (+ {l} (* 2 {r}))) (>= (+ (* 2 p) q) (+ (* 2 {l}) {r})))))\n'
 return z+'(check-sat)\n'
if __name__=='__main__':
 for d in [2,3,4,5]:
  print('den',d)
  for c in ['M','one-low','one-half','one-full','two-low','two-half','two-large']:
   z=more(c,d);r=query(z).strip();print(c,r,query(z+'(get-value (h u v p q))') if r=='sat' else '')
