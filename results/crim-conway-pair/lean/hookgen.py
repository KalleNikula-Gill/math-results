from pathlib import Path
ssrc=(Path('../crim')/'generate_certificate.py').read_text()
exec(ssrc[ssrc.index('def gen('):ssrc.index('t,o=quotient')].replace('ss,tt=gen(init,tr)',''))
# complete H^a V^b blocks, store up to 2 normalized blocks
def inc(a):return (1,2,3,2)[a]
def settle(k,a,b):
 if not b:return k
 if len(k)>=2:return ((4,4),)*3
 return k+((a,b),)
def tr(s,c):
 k,a,b=s
 if c==0:
  if b:k=settle(k,a,b);a=b=0
  a=inc(a)
 elif a:b=inc(b)
 return k,a,b
def outs(s):
 k=settle(*s)
 if not k:return (0,1,0,1)
 if len(k)==1:
  a,b=k[0]
  if min(a,b)==1:
   length=max(a,b)
   return (0,0,length%2,0) # normal strips never zero
 if len(k)==2 and k[0][0]==k[1][1]==1:
  a,b=k[0][1],k[1][0]
  return (0,a%2 and b%2,(1-a%2)*(1-b%2),int(a%2==b%2))
 return (1,0,0,0)
ss,tt=gen(((),0,0),tr)
ds=[quotient(tt,[int(outs(s)[j]) for s in ss]) for j in range(4)]
def pre(t,m,b):return sum(((m>>row[b])&1)<<i for i,row in enumerate(t))
def nx(s,b):
 out=[]
 for j,(t,o) in enumerate(ds):
  g,d=s[2*j:2*j+2];out+= [pre(t,g,b),g|pre(t,d,b)]
 f=s[-1]
 return tuple(out+[(1 if b==1 else 3) if f==0 else (3 if f==3 else 1 if b==1 else 2)])
ini=tuple(v for t,o in ds for v in (sum(x<<i for i,x in enumerate(o)),0))+(0,)
rs,rt=gen(ini,nx)
print('ns',*[len(t) for t,o in ds],len(rs))
for bad,dbad,one,done,zero,dzero,norm,dnorm,f in rs:
 if f in (0,2) and not bad&1:
  assert not dbad&1
  assert bool(one&1)==((f==0 or dzero&1) and not done&1)
  assert bool(zero&1)==(f==2 and not dzero&1)
  assert bool(norm&1)==(not dnorm&1)
f=open('HookTables.lean','w')
def emit(s):print(s,file=f)
def ar(xs):return '#['+', '.join(map(str,xs))+']'
emit('''import Generic
namespace CrimSix.Hook
open Letter
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000''')
k=len(rs)
emit(f'abbrev K := Fin {k}')
def trans(name,ty,table):
 for j,x in enumerate(['H','V']):emit(f'private def {name}{x} : Array {ty} := {ar(row[j] for row in table)}')
 emit(f'def {name} (s : {ty}) (b : Letter) : {ty} := (match b with | H => {name}H | V => {name}V)[s.val]!')
trans('jump','K',rt)
emit("abbrev track := scan' jump 0")
for i,name in enumerate(['Bad','One','Zero','Normal']):
 t,o=ds[i];ty=f'(Fin {len(t)})'
 trans('t'+name,ty,t)
 emit(f'private def ac{name} : Array Bool := {ar(str(bool(x)).lower() for x in o)}\ndef a{name} (q : {ty}) := ac{name}[q.val]!')
 for j,b in [(0,'g'),(1,'d')]:
  emit(f'private def {b}A{name} : Array Nat := {ar(row[2*i+j] for row in rs)}\ndef {b}{name} (s : K) := {b}A{name}[s.val]!')
 n=name
 emit(f'''abbrev {n} (w : Word) := hit t{n} a{n} 0 w
theorem eq{n} (w : Word) :
 (bits (g{n} (track w)) (0 : {ty}) = {n} w) ∧
 (bits (d{n} (track w)) (0 : {ty}) = true ↔ ∃ v, Delete w v ∧ {n} v = true) := by
 apply verify
 · decide +kernel
 · decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
theorem norm{n} (w : Word) : {n} (norm w) = {n} w := norm_hit _ _ _ (by decide +kernel) rfl _
''')
emit(f'private def fmtA : Array Nat := {ar(row[-1] for row in rs)}\ndef fmtH (s : K) := fmtA[s.val]!')
emit('''theorem trackedFmt (w : Word) : fmtH (track w) = form w := by
 have ht (s : K) (b : Letter) : fmtH (jump s b) = formStep (fmtH s) b := by
   cases b <;> revert s <;> decide +kernel
 induction w with
 | nil => rfl
 | cons b w ih => exact (ht _ _).trans (congrArg (fun n => formStep n b) ih)
''')
def bt(n,p):return f'bits ({p}{n} s) (0 : Fin {len(ds[["Bad","One","Zero","Normal"].index(n)][0])})'
def truth(): return f'''theorem localCert (s : K) : (fmtH s = 0 ∨ fmtH s = 2) → {bt('Bad','g')} = false →
 {bt('Bad','d')} = false ∧
 ({bt('One','g')} = true ↔ (fmtH s = 0 ∨ {bt('Zero','d')} = true) ∧ ¬{bt('One','d')} = true) ∧
 ({bt('Zero','g')} = true ↔ fmtH s = 2 ∧ ¬{bt('Zero','d')} = true) ∧
 ({bt('Normal','g')} = true ↔ ¬{bt('Normal','d')} = true) := by
 revert s; decide +kernel'''
emit(truth());emit('end CrimSix.Hook')
