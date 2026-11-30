import Std
set_option maxRecDepth 2048
set_option maxHeartbeats 0
namespace PrimePrefix
/-- Trial division, adequate for the six small prefix witnesses. -/
def primeByTrial (n : Nat) : Bool :=
  n>1 && (List.range n).all (fun x => x<2 || n%x ≠ 0)
def data : List (Nat × Nat × Nat × Nat) :=
  [(1,2,0,2),(2,3,1,31),(3,5,2,503),(4,7,3,7001),(5,11,3,11003),(6,13,4,130003)]
theorem initial_witnesses :
    data.all (fun (n,p,e,w) =>
      ((List.range (p+1)).filter primeByTrial).length=n &&
      primeByTrial p && primeByTrial w &&
      10^(n-1) ≤ w && w < 10^n && w/10^e = p) = true := by native_decide
theorem width (p : Nat) (e : Nat) :
    (p+1)*10^e=p*10^e+10^e := by simp [Nat.add_mul]
#print axioms initial_witnesses
#print axioms width
end PrimePrefix
