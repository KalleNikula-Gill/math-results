from clear_adj import plans
from smtcheck import query
def run():
 count=0
 for h0 in (4,5): # residues 1,2
  for m in range(8):
   for e in range(3):
    # all same templates for h≥4 fixed mod3; impose a+b<=5 plus the boundary a+b=6 (larger unnecessary)
    def dictp(h):return {tuple(v[2:]):v[:2] for v in plans(1,m,e,h) if (v[2]!='kit' or v[3]+v[4]<=6)}
    A=dictp(h0);B=dictp(h0+3);assert A.keys()==B.keys()
    C=['(>= h 4)',f'(= (mod h 3) {h0%3})','(>= p 0)','(>= q 0)']
    T=f'(- (* 6 h) {2+m.bit_count()})'
    C += [f'(>= (+ (* 4 p) (* 3 q)) (* 3 {T}))',f'(>= (+ (* 3 p) (* 4 q)) (* 3 {T}))']
    for key,xy in A.items():
     costs=[]
     for a,b in zip(xy,B[key]):
      assert (b-a)%3==0
      z=(b-a)//3;costs.append(f'(+ (* {z} h) {a-z*h0})')
     C+=[f'(or (< (+ p (* 2 q)) {costs[0]}) (< (+ (* 2 p) q) {costs[1]}))']
    cmd='(set-logic QF_LIA)\n'+''.join(f'(declare-const {x} Int)\n'for x in 'hpq')+''.join(f'(assert {x})\n'for x in C)+'(check-sat)'
    assert query(cmd).strip()=='unsat',(m,e,h0);count+=1
 print('exact universal adjacent cases:',count,'UNSAT')
if __name__=='__main__':run()
