import Std

namespace PrimorialWalk

/-- A least-unused step cannot skip a prime level once the complementary
primorial quotient is eligible and the proposed oversized step is a multiple
of that quotient with a further prime factor. The paper supplies the
prime-support reasoning that produces these hypotheses. -/
theorem noSkip (eligible unused : Nat → Prop) (chosen c d : Nat)
    (least : ∀ v, eligible v → unused v → chosen ≤ v)
    (hc : 0 < c) (hd : 2 ≤ d) (ce : eligible c) (cu : unused c)
    (hp : chosen = c*d) : False := by
  have h := least c ce cu
  have hm := Nat.mul_le_mul_left c hd
  omega

/-- If the next target primorial quotient is eligible, the chosen entry
does not exceed the target primorial. -/
theorem belowTarget (eligible unused : Nat → Prop) (chosen c P : Nat)
    (least : ∀ v, eligible v → unused v → chosen ≤ v)
    (ce : eligible c) (cu : unused c) (hP : 0 < P) (hc : c ∣ P) :
    chosen ≤ P :=
  Nat.le_trans (least c ce cu) (Nat.le_of_dvd hP hc)

#print axioms noSkip
#print axioms belowTarget
end PrimorialWalk
