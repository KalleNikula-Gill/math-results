import Std
set_option maxRecDepth 2048
set_option maxHeartbeats 0
namespace SuccessorCapacity
/-- Capacity test from the two-bank cycle-switching argument. -/
theorem have_switch (k T J badA badB outside : Nat)
    (hJ : 2*(k+1)*T+2 ≤ J) (ha : badA ≤ T) (hb : badB ≤ k*T)
    (hout : J ≤ 2*outside) : badA+badB < outside := by
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_add] at hJ
  omega

/-- Range of row and column capacities after reserving the extra template copy. -/
theorem remaining_margins (d q J supply : Nat)
    (hd0 : 1 ≤ d) (hd : d ≤ 2)
    (hq : 1000+d*J ≤ q) (hq' : q < 1000+d*J+d)
    (hs : q ≤ supply + 3) (hs' : supply ≤ q+1) :
    995 ≤ supply - (d*J+d) ∧ supply-(d*J+d) ≤ 1000 := by omega


#print axioms have_switch
#print axioms remaining_margins
end SuccessorCapacity
