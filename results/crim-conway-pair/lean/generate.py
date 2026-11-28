from pathlib import Path
import re
base=Path('../crim')
s=(base/'generate_certificate.py').read_text().split("print('DFA'")[0]
s=s.replace('1,0,0,0,0,0','1,0,0,0,0,0,1').replace('A,p,r,e,a,b=s','A,p,r,e,a,b,F=s').replace('return A,p,r,e\n','return A,p,r,e,F\n').replace('e^(a%2)^(b%2))','e^(a%2)^(b%2), int((A and l) or (F and rgt)))').replace('A,p,r,e=flush(s)','A,p,r,e,F=flush(s)').replace('return A,p,r,e,a,b','return A,p,r,e,a,b,F').replace('r==p','(r^p)==F')
exec(s)
O=sum(x<<i for i,x in enumerate(o))
def pre(m,b):return sum(((m>>t[i][b])&1)<<i for i in range(len(t)))
def nxt(s,b):
 g,d,fmt,par=s
 return pre(g,b),g|pre(d,b), ((1 if b==1 else 3) if fmt==0 else (3 if fmt==3 else 1 if b==1 else 2)),1-par
rs,rt=gen((O,0,0,0),nxt)
for g,d,f,par in rs:
 if f in (0,2):assert (g&1)==(f==2 and not(d&1)) and (not(g&1) or not par)
print(len(t),len(rs),len(ss))
src=(base/'BoundaryGame.lean').read_text()
q=lambda i:f'q{i}'
lines=lambda xs:'\n'.join(xs)+'\n'
def array(xs):return '#[ '+', '.join(map(str,xs))+' ]'
n=len(t)
src=src[:src.index('inductive Q')]+ 'inductive Q | '+' | '.join(map(q,range(n)))+' deriving DecidableEq\nopen Q\ndef go : Q → Letter → Q\n'+lines(f'| {q(i)}, {b} => {q(row[j])}' for i,row in enumerate(t) for j,b in enumerate(['H','V']))+'def acc : Q → Bool\n'+lines(f'| {q(i)} => {str(bool(z)).lower()}' for i,z in enumerate(o))+src[src.index('def eval'):]
for name,arr in [('aH',[v[0] for v in rt]),('aV',[v[1] for v in rt]),*[(i,[x[j] for x in rs]) for j,i in enumerate(['Gs','Ds','fmts','paritys'])]]:
 src=re.sub(r'(private def '+name+r' : Array \w+ := ).*',lambda m:m[1]+array(arr),src)
src=src.replace('Fin 155',f'Fin {len(rs)}').replace('Fin 17',f'Fin {n}')
for start,end in [('def num : Q → Nat','def check'),(f'def pos : Q → Fin {n}','instance :')]:
 src=src[:src.index(start)]+start+'\n'+lines(f'| {q(i)} => {i}' for i in range(n))+src[src.index(end):]
src=re.sub(r'(def ofPos .*? := ).*',lambda m:m[1]+array(map(q,range(n)))+'[i.val]!',src)
src=src.replace('= !check (D s) q0','= (decide (fmt s = 2) && !check (D s) q0)')
src=src.replace('def Losing (w : Word) : Prop := ∀ v','def Losing (w : Word) : Prop := form (norm w) = 2 ∧ ∀ v')
start=src.index('   rw [Losing,he,hc]')
end=src.index('theorem even_length',start)
src=src[:start]+'''   rw [Losing,he,hc,fmt_scan]
   simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
   apply and_congr_right
   intro _
   constructor
   · intro h
     cases hy : check (D (scan (norm w))) q0 with
     | false => rfl
     | true =>
       obtain ⟨v,hm,hv⟩ := hd.mpr hy
       exact False.elim (h _ hm ((step hm).mpr hv))
   · intro h v hm hv
     have hy := hd.mp ⟨v,hm,(step hm).mp hv⟩
     rw [hy] at h; contradiction

'''+src[end:]
src=src.replace('namespace BoundaryGame','namespace CrimSix').replace('end BoundaryGame','end CrimSix').replace('Independent normal-play verification','Independent misère-play verification')
src=src.replace('import Std','import Std\nset_option warningAsError true')
Path('CrimSix.lean').write_text(src)
