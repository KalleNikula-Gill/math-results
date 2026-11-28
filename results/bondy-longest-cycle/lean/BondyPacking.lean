import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The path-chord packing argument, with the consequences of short cycles
    for one chord and for a crossed pair stated explicitly as hypotheses. -/
namespace BondyPacking

open Finset

/-- On a path numbered 1,...,p, let N i be the set of indices adjacent to i
within the path vertex set. In a graph without cycles longer than s, a chord
can span at most s-1 positions (taking s≥2); a pair of crossed chords gives
the second length bound below. These geometric bounds, not a packedness
hypothesis, are the inputs. No maximality of the path is needed here. -/
theorem path_excess_le {p s : ℕ} (hs : 2 ≤ s) (N : ℕ → Finset ℕ)
    (inside : ∀ i ∈ Icc 1 p, N i ⊆ Icc 1 p)
    (loopless : ∀ i ∈ Icc 1 p, i ∉ N i)
    (span : ∀ i ∈ Icc 1 p, ∀ j ∈ N i, i < j+s ∧ j < i+s)
    (cross : ∀ i ∈ Icc 1 p, ∀ j ∈ Icc 1 p, ∀ a ∈ N j, ∀ b ∈ N i,
      a < i → i < j → j < b → (i-a)+(b-j)+2 ≤ s) :
    ∑ i ∈ Icc 1 p, ((N i).card+1-s) ≤ 2*p-s-2 := by
  classical
  let S := Icc 1 p
  let A := S.filter fun i => s ≤ (N i).card
  let M := fun i => insert i (N i)
  have ne : ∀ i, (M i).Nonempty := fun i => ⟨i, mem_insert_self ..⟩
  let l := fun i => (M i).min' (ne i)
  let r := fun i => (M i).max' (ne i)
  have lm (i) : l i ∈ M i := min'_mem ..
  have rm (i) : r i ∈ M i := max'_mem ..
  have bounds (i) {j} (hj : j ∈ M i) : l i ≤ j ∧ j ≤ r i :=
    ⟨min'_le _ _ hj, le_max' _ _ hj⟩
  have prop (i) (hi : i ∈ A) :
      1 ≤ l i ∧ r i ≤ p ∧ l i < i ∧ i < r i ∧
      i < l i+s ∧ r i < i+s ∧ l i ∈ N i ∧ r i ∈ N i ∧
      (N i).card ≤ r i-l i := by
    obtain ⟨hiS, hcard⟩ := mem_filter.mp hi
    have hiS' : i ∈ Icc 1 p := hiS
    have inc : M i ⊆ Icc 1 p := insert_subset hiS' (inside i hiS')
    have h1 := (mem_Icc.mp (inc (lm i))).1
    have hp := (mem_Icc.mp (inc (rm i))).2
    have hli := bounds i (mem_insert_self i (N i))
    have hlen : (M i).card ≤ (Icc (l i) (r i)).card :=
      card_le_card fun j hj => mem_Icc.mpr (bounds i hj)
    rw [show (M i).card = (N i).card+1 from card_insert_of_notMem (loopless i hiS'),
      Nat.card_Icc] at hlen
    have hspan {j} (hj : j ∈ M i) : i < j+s ∧ j < i+s := by
      rcases mem_insert.mp hj with rfl | h
      · omega
      · exact span _ hiS' _ h
    have hleft := hspan (lm i)
    have hright := hspan (rm i)
    have lt1 : l i < i := by omega
    have lt2 : i < r i := by omega
    exact ⟨h1,hp,lt1,lt2,hleft.1,hright.2,
      (mem_insert.mp (lm i)).resolve_left (by omega),
      (mem_insert.mp (rm i)).resolve_left (by omega),by omega⟩
  let I := fun i => Icc (i+l i) (i+r i-s)
  have ordered {i j} (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) :
      i+r i-s < j+l j := by
    obtain ⟨_,_,_,_,_,hir,_,hr,_⟩ := prop i hi
    obtain ⟨_,_,_,_,hjl,_,hl,_,_⟩ := prop j hj
    by_cases h₁ : l j < i
    · by_cases h₂ : j < r i
      · have := cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (l j) hl (r i) hr h₁ hij h₂
        omega
      · omega
    · omega
  have disj : A.toSet.PairwiseDisjoint I := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
    obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
    rcases lt_or_gt_of_ne hn with h | h
    · have := ordered hi hj h
      omega
    · have := ordered hj hi h
      omega
  have cover : A.biUnion I ⊆ Icc 2 (2*p-s-1) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := mem_biUnion.mp hx
    obtain ⟨hl,hr,hil,hir,_⟩ := prop i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hix
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ i ∈ A, ((N i).card+1-s) := by
      symm
      apply sum_subset (filter_subset ..)
      intro i hi hni
      have h : ¬ s ≤ (N i).card := fun h => hni (mem_filter.mpr ⟨hi,h⟩)
      omega
    _ ≤ ∑ i ∈ A, (I i).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨_,_,_,_,_,_,_,_,h⟩ := prop i hi
      simp only [I,Nat.card_Icc]
      omega
    _ = (A.biUnion I).card := (card_biUnion disj).symm
    _ ≤ _ := (card_le_card cover).trans (by rw [Nat.card_Icc]; omega)

#print axioms path_excess_le
end BondyPacking

namespace BondyPacking
open Finset

/-- Every simple cyclic walk with at least three vertices has length ≤ s.
Using a natural-number index rather than Fin makes the wrap edge explicit. -/
def ShortCycles {V : Type*} (E : V → V → Prop) (s : ℕ) : Prop :=
  ∀ (m : ℕ) (f : ℕ → V), 3 ≤ m →
    (∀ u < m, ∀ v < m, f u = f v → u = v) →
    (∀ t, t+1 < m → E (f t) (f (t+1))) →
    E (f (m-1)) (f 0) → m ≤ s

/-- Graph-level conclusion on any simple path in a graph of circumference ≤s.
The count includes all graph edges between vertices of the path, not merely
the edges used to traverse it. The graph need not be finite. -/
theorem graph_path_excess_le {V : Type*} (E : V → V → Prop) [DecidableRel E]
    (sym : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {p s : ℕ} (hs : 2 ≤ s) (short : ShortCycles E s)
    (x : ℕ → V)
    (unique : ∀ u ∈ Icc 1 p, ∀ v ∈ Icc 1 p, x u = x v → u = v)
    (step : ∀ i, 1 ≤ i → i < p → E (x i) (x (i+1))) :
    ∑ i ∈ Icc 1 p, (((Icc 1 p).filter fun j => E (x i) (x j)).card+1-s)
      ≤ 2*p-s-2 := by
  have span' {a b : ℕ} (ha : a ∈ Icc 1 p) (hb : b ∈ Icc 1 p)
      (hab : a < b) (he : E (x a) (x b)) : b < a+s := by
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
    by_cases h : b-a+1 < 3
    · omega
    have hcycle := short (b-a+1) (fun t => x (a+t)) (by omega)
      (by
        intro u hu v hv eq
        have := unique (a+u) (mem_Icc.mpr ⟨by omega,by omega⟩)
          (a+v) (mem_Icc.mpr ⟨by omega,by omega⟩) eq
        omega)
      (by
        intro t ht
        exact step (a+t) (by omega) (by omega))
      (by
        simp only [Nat.add_zero]
        convert sym he using 2; omega)
    omega
  apply path_excess_le hs
  · intro i hi
    exact filter_subset ..
  · intro i _ hi
    exact irr _ (mem_filter.mp hi).2
  · intro i hi j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact ⟨by omega,span' hi hj h he⟩
    · omega
    · exact ⟨span' hj hi h (sym he),by omega⟩
  · intro i hi j hj a ha b hb hai hij hjb
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
    let m := (i-a)+(b-j)+2
    let idx := fun t => if t ≤ i-a then a+t else b-(t-(i-a)-1)
    have range' (t) (ht : t < m) : idx t ∈ Icc 1 p := by
      apply mem_Icc.mpr
      dsimp [idx,m] at *
      split <;> constructor <;> omega
    apply short m (fun t => x (idx t)) (by dsimp [m]; omega)
    · intro u hu v hv eq
      have he := unique _ (range' u hu) _ (range' v hv) eq
      dsimp [idx] at he
      dsimp [m] at hu hv
      split at he <;> split at he <;> omega
    · intro t ht
      dsimp [m] at ht
      dsimp [idx]
      split
      · split
        · exact step (a+t) (by omega) (by omega)
        · convert eb using 2 <;> omega
      · split
        · omega
        · have ew := step (b-(t+1-(i-a)-1)) (by omega) (by omega)
          convert sym ew using 2; omega
    · have left : idx (m-1) = j := by dsimp [idx,m]; split <;> omega
      have right : idx 0 = a := by simp [idx]
      rwa [left,right]

#print axioms graph_path_excess_le
end BondyPacking

namespace BondyPacking
open Finset

/-- The summation step for attachments labeled by path indices. For adjacent
sites on the rim, the gap must accommodate the external detour of length at
least two plus the distance between any pair of their labels. Only
bijectivity of the successor is needed for summation. -/
theorem attachment_spacing {T : Type*} [Fintype T] (next : T ≃ T)
    (A : T → Finset ℕ) (ne : ∀ z, (A z).Nonempty) (gap : T → ℕ)
    (room : ∀ z, ∀ a ∈ A z, ∀ b ∈ A (next z),
      a+2 ≤ b+gap z ∧ b+2 ≤ a+gap z) :
    Fintype.card T + ∑ z, (A z).card ≤ ∑ z, gap z := by
  classical
  let l := fun z => (A z).min' (ne z)
  let r := fun z => (A z).max' (ne z)
  have width (z) : (A z).card + l z ≤ r z+1 := by
    have h : (A z).card ≤ (Icc (l z) (r z)).card :=
      card_le_card fun j hj => mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
    have hl : l z ≤ r z := min'_le _ _ (max'_mem ..)
    rw [Nat.card_Icc] at h
    omega
  have localBound (z) :
      (1+(A z).card)+(1+(A (next z)).card) ≤ gap z+gap z := by
    have h₁ := (room z (r z) (max'_mem ..) (l (next z)) (min'_mem ..)).1
    have h₂ := (room z (l z) (min'_mem ..) (r (next z)) (max'_mem ..)).2
    have w₁ := width z
    have w₂ := width (next z)
    omega
  have all := sum_le_sum (s := univ) (fun z _ => localBound z)
  rw [sum_add_distrib,sum_add_distrib, next.sum_comp (fun z => 1+(A z).card)] at all
  simp only [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_one] at all
  omega

#print axioms attachment_spacing
end BondyPacking

namespace BondyPacking

/-- Integer bookkeeping closes the contradiction once the graph estimates
have been obtained. D is summed off-cycle endpoint degree; Z is the number
of attachment sites; I is the total number of their endpoint incidences. -/
theorem degree_contradiction {n k p q δ t D Z I C : ℤ}
    (hq : 1 ≤ q) (hqdef : δ = q+k-1) (hp : k ≤ p)
    (hyp : n+k*(k-1) ≤ (k+1)*δ)
    (off : C+p+t ≤ n) (attachments : Z+I ≤ C)
    (sites : q+1 ≤ Z) (inc : p*δ ≤ I+D)
    (endpoint : D ≤ k*p+t-k-1) : False := by
  subst δ
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ q by omega)]

#print axioms degree_contradiction
end BondyPacking
