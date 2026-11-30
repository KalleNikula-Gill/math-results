import Std
set_option maxRecDepth 2048
set_option maxHeartbeats 0
namespace PellCertificate
def U : Nat := 842401
def V : Nat := 233640
def seeds : List (Nat × Nat) :=
  [(25,7),(90,25),(155,43),(2989,829),(18446,5116),(355666,98644),(2194919,608761)]
def step (xy : Nat × Nat) : Nat × Nat :=
  (U*xy.1+13*V*xy.2, V*xy.1+U*xy.2)
def stream (j : Nat) : List (Nat × Nat) :=
  match j with | 0 => seeds | j+1 => (stream j).map step
def terms (count : Nat) : Array Nat :=
  (List.flatten ((List.range count).map stream)).toArray.map (fun xy => (xy.1+1)/13)
def diff (s : Array Nat) (j : Nat) : Nat := (s[j+1]! - s[j]!) % 101
def inverse : List (List Nat) := [[80, 12, 71, 33, 55, 29, 18, 89, 30, 77, 5, 17, 16, 46], [12, 71, 33, 55, 29, 18, 52, 30, 77, 5, 17, 16, 46, 21], [71, 33, 55, 29, 18, 52, 80, 77, 5, 17, 16, 46, 21, 89], [33, 55, 29, 18, 52, 80, 53, 5, 17, 16, 46, 21, 89, 30], [55, 29, 18, 52, 80, 53, 92, 17, 16, 46, 21, 89, 30, 68], [29, 18, 52, 80, 53, 92, 61, 16, 46, 21, 89, 30, 68, 46], [18, 52, 80, 53, 92, 61, 19, 46, 21, 89, 30, 68, 46, 72], [89, 30, 77, 5, 17, 16, 46, 71, 65, 29, 64, 93, 39, 26], [30, 77, 5, 17, 16, 46, 21, 65, 29, 64, 93, 39, 26, 12], [77, 5, 17, 16, 46, 21, 89, 29, 64, 93, 39, 26, 12, 71], [5, 17, 16, 46, 21, 89, 30, 64, 93, 39, 26, 12, 71, 24], [17, 16, 46, 21, 89, 30, 68, 93, 39, 26, 12, 71, 24, 96], [16, 46, 21, 89, 30, 68, 46, 39, 26, 12, 71, 24, 96, 84], [46, 21, 89, 30, 68, 46, 72, 26, 12, 71, 24, 96, 84, 85]]
theorem inverse_certificate :
    let s := terms 4
    ∀ i j : Fin 14,
      ((List.range 14).map (fun k => diff s (i.val+k) * inverse[k]![j.val]!)).sum % 101 =
      (if i = j then 1 else 0) := by native_decide

theorem norm_and_first_seed_order :
    U^2 = 13*V^2+1 ∧ U%13=1 ∧
    (seeds.map Prod.fst).zipIdx.all (fun p =>
      p.2 = 0 || (seeds[p.2-1]!).1 < p.1) = true ∧
    (step (25,7)).1 > 2194919 := by native_decide

#print axioms inverse_certificate
#print axioms norm_and_first_seed_order
end PellCertificate
