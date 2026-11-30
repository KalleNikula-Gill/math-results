import Std
set_option maxRecDepth 2048
set_option maxHeartbeats 0
namespace TriangleWitness
def ps : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491]
def m : Nat := ps.foldl (·*·) 1
def P : Nat := (ps.map (·+2)).foldl (·*·) 1
def s : Nat := (ps.filter (fun p =>
  (List.range p).any (fun x => (x*x+2)%p=0))).length
def t : Nat := 3*(m*m-1)/8
def n : Nat := (P+3^(s+1)+2)/6

theorem arithmetic_witness :
    ps.length=48 ∧ s=24 ∧ 8*t+3=3*m*m ∧ 6*n=P+3^(s+1)+2 ∧
    10^105 ≤ n ∧ n < 10^106 ∧ 10^210 ≤ t ∧ t < 10^211 ∧ t<n*n := by
    native_decide

theorem triangle_transform (u : Nat) :
    (2*u+1)^2 = 4*(u*(u+1))+1 := by grind

#print axioms arithmetic_witness
#print axioms triangle_transform
end TriangleWitness
