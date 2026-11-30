import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace ShannonOmega
variable {Colors : Type} (color : Nat → Colors)

/-- An exact consequence of the greedy rule: the first selection
past a cutoff cannot skip three unused earlier values of distinct colors. -/
theorem no_three_skips (used : Nat → Prop) (p q picked a b c : Nat)
    (greedy : ∀ x, ¬used x → color x ≠ color p → color x ≠ color q → picked ≤ x)
    (ha : a < picked) (hb : b < picked) (hc : c < picked)
    (ua : ¬used a) (ub : ¬used b) (uc : ¬used c)
    (ab : color a ≠ color b) (ac : color a ≠ color c) (bc : color b ≠ color c) : False := by
  classical
  have h (x : Nat) (hx : x < picked) (hu : ¬used x) :
      color x = color p ∨ color x = color q := by
    by_cases h₁ : color x = color p
    · exact Or.inl h₁
    by_cases h₂ : color x = color q
    · exact Or.inr h₂
    exact False.elim ((Nat.not_le_of_lt hx) (greedy x hu h₁ h₂))
  rcases h a ha ua with h₁|h₁ <;> rcases h b hb ub with h₂|h₂ <;>
    rcases h c hc uc with h₃|h₃ <;> first
    | exact ab (h₁.trans h₂.symm)
    | exact ac (h₁.trans h₃.symm)
    | exact bc (h₂.trans h₃.symm)

#print axioms no_three_skips
end ShannonOmega
