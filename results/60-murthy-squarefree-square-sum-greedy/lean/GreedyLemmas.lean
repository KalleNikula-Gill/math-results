import Std

namespace SquarefreeWalk

def Adj (x y : Nat) : Prop := ∃ k : Nat, x+y = k^2

/-- A parent at most the last square gap is the least possible positive
neighbor of k²-y. This is the arithmetic input to (4). -/
theorem leastNeighbor (k y z : Nat) (hy : 0 < y)
    (hgap : y ≤ 2*k-1) (hz : 0 < z) (ha : Adj (k^2-y) z) :
    y ≤ z := by
  have hk : k = (k-1)+1 := by omega
  let r := k-1
  have hkr : k = r+1 := hk
  have hid : k^2 = r^2 + 2*r + 1 := by rw [hkr]; grind
  have hcut : r^2 ≤ k^2-y := by omega
  rcases ha with ⟨w, hw⟩
  have hk' : k ≤ w := by
    by_cases hh : k ≤ w
    · exact hh
    · have hrw : w ≤ r := by omega
      have hpow := Nat.pow_le_pow_left hrw 2
      omega
  have hg := Nat.pow_le_pow_left hk' 2
  omega

/-- The omitted-parent propagation rule, with the greedy condition
stated as a property of the successor on the walk. -/
theorem omitted_parent (V F : Nat → Prop) (next : Nat → Nat)
    (visNext : ∀ x, V x → V (next x))
    (posNext : ∀ x, V x → 0 < next x)
    (adjNext : ∀ x, V x → Adj x (next x))
    (minimal : ∀ x y, V x → F y → ¬V y → Adj x y → next x ≤ y)
    (k y : Nat) (hy : 0 < y) (hF : F y) (hO : ¬V y)
    (hgap : y ≤ 2*k-1) :
    ¬V (k^2-y) := by
  intro hx
  have hadj : Adj (k^2-y) y := by
    refine ⟨k, ?_⟩
    have hpow : k^2 = (k-1)^2+2*(k-1)+1 := by
      have hk : k = (k-1)+1 := by omega
      have hp : ((k-1)+1)^2 = (k-1)^2+2*(k-1)+1 := by grind
      calc k^2 = ((k-1)+1)^2 := congrArg (fun t : Nat => t^2) hk
           _ = _ := hp
    omega
  have hupper := minimal _ y hx hF hO hadj
  have hlower := leastNeighbor k y _ hy hgap (posNext _ hx) (adjNext _ hx)
  have heq : next (k^2-y) = y := by omega
  exact hO (heq ▸ visNext _ hx)

#print axioms leastNeighbor
#print axioms omitted_parent
end SquarefreeWalk
