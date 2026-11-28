import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

namespace Bermond

/-- The chosen cycle in the in-neighborhood of y omits x if y is a source
    in x's out-neighborhood. The two hypotheses on C express closure under
    one cycle successor and containment in y's in-neighborhood. -/
theorem local_cycle_omits_source {V : Type*} (arc C : V → V → Prop)
    (hIn : ∀ y u, C y u → arc u y)
    (hSucc : ∀ y u, C y u → ∃ w, C y w ∧ arc u w)
    (x y : V) (hSource : ∀ w, arc x w → ¬ arc w y) :
    ¬ C y x := by
  intro hx
  obtain ⟨w, hw, hxw⟩ := hSucc y x hx
  exact hSource w hxw (hIn y w hw)

/-- Every vertex whose out-neighborhood has a source accounts for a distinct
    omitted predecessor incidence in the family of chosen local cycles. -/
theorem omitted_incidence_count {V : Type*} [Fintype V] (arc C : V → V → Prop)
    [DecidablePred (fun p : V × V => arc p.1 p.2 ∧ ¬ C p.2 p.1)]
    (hIn : ∀ y u, C y u → arc u y)
    (hSucc : ∀ y u, C y u → ∃ w, C y w ∧ arc u w)
    (P : V → Prop) [DecidablePred P]
    (hSource : ∀ x, P x → ∃ y, arc x y ∧ ∀ w, arc x w → ¬ arc w y) :
    Fintype.card {x // P x} ≤ Fintype.card {p : V × V // arc p.1 p.2 ∧ ¬ C p.2 p.1} := by
  classical
  let y (x : {x // P x}) := Classical.choose (hSource x.val x.property)
  let f (x : {x // P x}) : {p : V × V // arc p.1 p.2 ∧ ¬ C p.2 p.1} :=
    ⟨(x.val, y x), (Classical.choose_spec (hSource x.val x.property)).1,
      local_cycle_omits_source arc C hIn hSucc x.val (y x)
        (Classical.choose_spec (hSource x.val x.property)).2⟩
  apply Fintype.card_le_of_injective f
  intro x z h
  exact Subtype.ext (congrArg (fun p : {p : V × V // arc p.1 p.2 ∧ ¬ C p.2 p.1} => p.val.1) h)

#print axioms local_cycle_omits_source
#print axioms omitted_incidence_count

end Bermond
