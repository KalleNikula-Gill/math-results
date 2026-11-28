import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

/-! Deterministic witness-packing arguments in §1 of the random-translates
proof. For an occurrence w=(x,J) the origin is x and its support is x-J.
The abstract formulation allows distinct witnesses to have identical support. -/
namespace GreenPacking
open Finset

variable {W O V : Type*}

def Conflict (origin : W → O) (support : W → Finset V) (a b : W) : Prop :=
  origin a = origin b ∨ ¬Disjoint (support a) (support b)

def Packing (origin : W → O) (support : W → Finset V) (P : Finset W) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬Conflict origin support a b

private theorem conflict_symm {origin : W → O} {support : W → Finset V} {a b : W}
    (h : Conflict origin support a b) : Conflict origin support b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr fun e => h e.symm

/-- The two witnesses are distinct and listed in increasing order, so
the cardinality is exactly the number of unordered conflict pairs. -/
noncomputable def conflictPairs [LinearOrder W] (origin : W → O)
    (support : W → Finset V) (S : Finset W) : Finset (W × W) := by
  classical
  exact (S ×ˢ S).filter fun e => e.1 < e.2 ∧ Conflict origin support e.1 e.2

/-- Each unordered conflict is charged once, by ordering the witness labels.
Deleting its first endpoint for every conflict leaves an admissible packing. -/
theorem pack_after_conflicts [LinearOrder W] (origin : W → O) (support : W → Finset V)
    (S : Finset W) :
    ∃ P ⊆ S, Packing origin support P ∧
      S.card ≤ P.card + (conflictPairs origin support S).card := by
  classical
  let E := conflictPairs origin support S
  let D := E.image Prod.fst
  refine ⟨S \ D, sdiff_subset, ?_, ?_⟩
  · have aux : ∀ a ∈ S \ D, ∀ b ∈ S \ D, a < b → ¬Conflict origin support a b := by
      intro a ha b hb hab hc
      have he : (a,b) ∈ E := by
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp ha).1, (mem_sdiff.mp hb).1⟩,
          hab, hc⟩
      exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(a,b), he, rfl⟩)
    intro a ha b hb hne hc
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux a ha b hb h hc
    · exact aux b hb a ha h (conflict_symm hc)
  · have hs : D ⊆ S := by
      intro w hw
      rcases mem_image.mp hw with ⟨ab, hab, rfl⟩
      exact (mem_product.mp (mem_filter.mp hab).1).1
    have hd : D.card ≤ E.card := card_image_le
    have he := card_sdiff_add_card_eq_card hs
    change S.card ≤ (S \ D).card + E.card
    omega

/-- The convex-distance certificate, without probability assumptions. Let P
be a witnessed packing in X, and assume every packing of these witnesses
that survives in Y has size at most u. A certificate of at most |P|·j
vertices in X contains at least |P|-u vertices missing from Y. -/
theorem packing_certificate [DecidableEq V] (origin : W → O) (support : W → Finset V)
    (P : Finset W) (X : Finset V) (j : ℕ) (hp : Packing origin support P)
    (hs : ∀ a ∈ P, support a ⊆ X) (hj : ∀ a ∈ P, (support a).card ≤ j) :
    ∃ C ⊆ X, C.card ≤ P.card * j ∧ ∀ (Y : Finset V) (u : ℕ),
      (∀ Q ⊆ P, Packing origin support Q → (∀ a ∈ Q, support a ⊆ Y) → Q.card ≤ u) →
      P.card ≤ u + (C \ Y).card := by
  classical
  let C := P.biUnion support
  refine ⟨C, ?_, card_biUnion_le_card_mul P support j hj, ?_⟩
  · intro v hv
    obtain ⟨a, ha, hv⟩ := mem_biUnion.mp hv
    exact hs a ha hv
  intro Y u hu
  let Q := P.filter (fun a => support a ⊆ Y)
  have hq : Q ⊆ P := filter_subset _ _
  have H : Q.card ≤ u := hu Q hq
    (fun a ha b hb => hp a (hq ha) b (hq hb))
    (fun _ h => (mem_filter.mp h).2)
  let D := P \ Q
  have fail (a : D) : ∃ v ∈ support a.val, v ∉ Y := by
    apply Finset.not_subset.mp
    intro hy
    exact (mem_sdiff.mp a.property).2 (mem_filter.mpr ⟨(mem_sdiff.mp a.property).1, hy⟩)
  let f (a : D) : ↥(C \ Y) := ⟨(fail a).choose, mem_sdiff.mpr
    ⟨mem_biUnion.mpr ⟨a.val, (mem_sdiff.mp a.property).1, (fail a).choose_spec.1⟩,
      (fail a).choose_spec.2⟩⟩
  have inj : Function.Injective f := by
    intro a b heq
    by_contra hne
    have nab : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    have dis : Disjoint (support a.val) (support b.val) := by
      by_contra h
      exact hp a.val (mem_sdiff.mp a.property).1 b.val (mem_sdiff.mp b.property).1 nab (Or.inr h)
    have hv : (fail a).choose = (fail b).choose := congrArg Subtype.val heq
    exact Finset.disjoint_left.mp dis (fail a).choose_spec.1 (hv ▸ (fail b).choose_spec.1)
  have hd : D.card ≤ (C \ Y).card := card_le_card_of_injective inj
  have he : D.card + Q.card = P.card := card_sdiff_add_card_eq_card hq
  omega

section Translates
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The vertices x-J used by an occurrence (x,J). -/
def vertices (w : G × Finset G) : Finset G :=
  w.2.image (fun b => w.1 - b)

theorem vertices_card (w : G × Finset G) : (vertices w).card = w.2.card :=
  card_image_of_injective w.2 sub_right_injective

/-- Concrete translation-witness version: the very same certificate works
simultaneously against every alternative sample and every low threshold. -/
theorem translate_certificate (P : Finset (G × Finset G)) (X : Finset G) (j : ℕ)
    (hp : Packing Prod.fst vertices P)
    (hs : ∀ w ∈ P, ∀ b ∈ w.2, w.1 - b ∈ X)
    (hj : ∀ w ∈ P, w.2.card = j) :
    ∃ C ⊆ X, C.card ≤ P.card * j ∧ ∀ (Y : Finset G) (u : ℕ),
      (∀ Q ⊆ P, Packing Prod.fst vertices Q → (∀ w ∈ Q, vertices w ⊆ Y) → Q.card ≤ u) →
      P.card ≤ u + (C \ Y).card := by
  apply packing_certificate Prod.fst vertices P X j hp
  · intro w hw v hv
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact hs w hw b hb
  · intro w hw
    rw [vertices_card, hj w hw]

omit [DecidableEq G] in
/-- Section 3, post-deletion matching. The deletion premise says that for
every remaining label b there is at most one high shift s with b ∈ X+s.
Two representations of x with B-labels b and c are aligned precisely when
b-(x-c) is high. Therefore a representation has at most one aligned partner
(even without imposing that a partner must be different from b). -/
theorem aligned_partner_unique (B X H : Finset G)
    (single : ∀ b ∈ B, ∀ s ∈ H, ∀ t ∈ H, b-s ∈ X → b-t ∈ X → s = t)
    {x b c d : G} (hb : b ∈ B) (hc : x-c ∈ X) (hd : x-d ∈ X)
    (hbc : b-(x-c) ∈ H) (hbd : b-(x-d) ∈ H) : c = d := by
  have he := single b hb _ hbc _ hbd
    (by simpa only [sub_sub_self] using hc)
    (by simpa only [sub_sub_self] using hd)
  exact sub_right_inj.mp (sub_right_inj.mp he)

end Translates

#print axioms pack_after_conflicts
#print axioms packing_certificate
#print axioms translate_certificate
#print axioms aligned_partner_unique
end GreenPacking
