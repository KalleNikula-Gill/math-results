import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators

namespace EvenStack

abbrev Config (V : Type*) := V → ℕ

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V]

def pile (x : V) (k : ℕ) : Config V := fun y => if y = x then k else 0

def Move (adj : V → V → Prop) (c c' : Config V) : Prop :=
  ∃ u v r, adj u v ∧ c = r + pile u 2 ∧ c' = r + pile v 1

abbrev Moves (adj : V → V → Prop) :=
  Relation.ReflTransGen (Move adj)

def weight (level : V → ℕ) (c : Config V) : ℕ :=
  ∑ x, c x * 2 ^ level x

def charge (level : V → ℕ) (c : Config V) : ZMod 3 :=
  ∑ x, (c x : ZMod 3) * (-1) ^ level x

omit [DecidableEq V] in
@[simp] lemma weight_add (level : V → ℕ) (a b : Config V) :
    weight level (a + b) = weight level a + weight level b := by
  simp [weight, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] lemma weight_pile (level : V → ℕ) (x : V) (k : ℕ) :
    weight level (pile x k) = k * 2 ^ level x := by simp [weight, pile, ite_mul]

omit [DecidableEq V] in
@[simp] lemma charge_add (level : V → ℕ) (a b : Config V) :
    charge level (a + b) = charge level a + charge level b := by
  simp [charge, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

@[simp] lemma charge_pile (level : V → ℕ) (x : V) (k : ℕ) :
    charge level (pile x k) = (k : ZMod 3) * (-1) ^ level x := by
  simp [charge, pile, apply_ite, ite_mul]

def Radial (adj : V → V → Prop) (level : V → ℕ) : Prop :=
  ∀ u v, adj u v → level u + 1 = level v ∨ level v + 1 = level u

lemma charge_move {adj : V → V → Prop} {level : V → ℕ} (hl : Radial adj level)
    {a b : Config V} (hm : Move adj a b) : charge level a = charge level b := by
  rcases hm with ⟨u,v,r,huv,rfl,rfl⟩
  have htwo : (2 : ZMod 3) = -1 := by decide
  simp only [charge_add, charge_pile, Nat.cast_ofNat, Nat.cast_one, one_mul]
  congr 1
  rcases hl u v huv with he | he
  · rw [← he, pow_succ, htwo, mul_comm]
  · rw [← he, pow_succ, mul_comm (2 : ZMod 3) _, mul_assoc]
    have hc : (-1 : ZMod 3) * 2 = 1 := by decide
    rw [hc, mul_one]

omit [Fintype V] in
lemma remove_pile {a : Config V} {x : V} {k : ℕ}
    (h : a x ≥ k) : ∃ r : Config V, a = r + pile x k := by
  refine ⟨fun y => a y - pile x k y, ?_⟩
  funext y
  by_cases hy : y = x
  · subst y
    simpa [pile, Pi.add_apply] using (Nat.sub_add_cancel h).symm
  · simp [pile, hy, Pi.add_apply]

omit [Fintype V] in
lemma pile_add (x : V) (a b : ℕ) :
    pile x (a + b) = pile x a + pile x b := by
  funext y
  by_cases h : y = x <;> simp [pile, h, Pi.add_apply]

omit [Fintype V] in
lemma pile_pos (x : V) (k : ℕ) : pile x k x = k := by simp [pile]

-- Marked weight has negative coefficient twice that of an ordinary pebble.
-- All statements use nonnegative quantities, with that term on the other side.
lemma mark_step {adj : V → V → Prop} {level : V → ℕ} (hl : Radial adj level)
    {a b : Config V} {m : V} (hm : Move adj (a + pile m 1) b) :
    ∃ a' m', b = a' + pile m' 1 ∧
      weight level a' + 2 * 2 ^ level m ≤ weight level a + 2 * 2 ^ level m' := by
  rcases hm with ⟨u,v,r,huv,he,rfl⟩
  have hp : 2 ^ level v ≤ 2 * (2 ^ level u : ℕ) ∧
      2 * (2 ^ level u : ℕ) ≤ 2 ^ level u + 2 * 2 ^ level v := by
    rcases hl u v huv with hh | hh
    · rw [← hh, pow_succ]
      omega
    · rw [← hh, pow_succ]
      omega
  by_cases ha : a u ≥ 2
  · obtain ⟨s,hs⟩ := remove_pile ha
    have hr : r = s + pile m 1 := by
      rw [hs, add_right_comm] at he
      exact (add_right_cancel he).symm
    refine ⟨s + pile v 1, m, ?_, ?_⟩
    · rw [hr, add_right_comm]
    · rw [hs]
      simp only [weight_add, weight_pile, one_mul]
      omega
  · have hlocal := congrFun he u
    have hmu : m = u := by
      by_contra hn
      simp [pile, Pi.add_apply, Ne.symm hn] at hlocal
      omega
    subst m
    simp only [Pi.add_apply, pile_pos] at hlocal
    have hau : a u ≥ 1 := by omega
    obtain ⟨s,hs⟩ := remove_pile hau
    have hr : r = s := by
      rw [hs, add_assoc, ← pile_add] at he
      exact (add_right_cancel he).symm
    refine ⟨r, v, rfl, ?_⟩
    rw [hr, hs]
    simp only [weight_add, weight_pile, one_mul]
    omega

lemma mark_run {adj : V → V → Prop} {level : V → ℕ} (hl : Radial adj level)
    {a b : Config V} {m : V} (hm : Moves adj (a + pile m 1) b) :
    ∃ a' m', b = a' + pile m' 1 ∧
      weight level a' + 2 * 2 ^ level m ≤ weight level a + 2 * 2 ^ level m' := by
  induction hm with
  | refl => exact ⟨a,m,rfl,le_rfl⟩
  | tail _ h ih =>
    obtain ⟨a₀,m₀,rfl,h₀⟩ := ih
    obtain ⟨a₁,m₁,he,h₁⟩ := mark_step hl h
    exact ⟨a₁,m₁,he,by omega⟩

lemma charge_run {adj : V → V → Prop} {level : V → ℕ} (hl : Radial adj level)
    {a b : Config V} (hm : Moves adj a b) : charge level a = charge level b := by
  induction hm with
  | refl => rfl
  | tail _ h ih => exact ih.trans (charge_move hl h)

def Stacks (adj : V → V → Prop) (c : Config V) : Prop :=
  ∃ x k, 0 < k ∧ Moves adj c (pile x k)

lemma obstruction {adj : V → V → Prop} {level : V → ℕ} (hl : Radial adj level)
    (o m : V) (ho : level o = 0) (n : ℕ) (hm : level m = n) (hn : n ≥ 2) :
    ¬ Stacks adj (pile o (2 * 2 ^ n - 3) + pile m 1) := by
  intro h
  obtain ⟨x,k,hk,hrun⟩ := h
  have hsmall : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hlarge : 2 ≤ 2 ^ n := by
    have hh : 2 ^ 1 ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using hh
  have hsum : (2 * 2 ^ n - 3) + 3 = 2 * 2 ^ n := by omega
  have hc' := congrArg (fun j : ℕ => (j : ZMod 3)) hsum
  have htwo : (2 : ZMod 3) = -1 := by decide
  have hzero : (3 : ZMod 3) = 0 := by decide
  have hneg : ((2 * 2 ^ n - 3 : ℕ) : ZMod 3) = -((-1 : ZMod 3) ^ n) := by
    push_cast at hc'
    simpa only [hzero, add_zero, htwo, neg_one_mul] using hc'
  have hinit : charge level (pile o (2 * 2 ^ n - 3) + pile m 1) = 0 := by
    simp [ho, hm, hneg]
  have hfinal : charge level (pile x k) = 0 := (charge_run hl hrun).symm.trans hinit
  have hcast : (k : ZMod 3) = 0 := by
    rw [charge_pile] at hfinal
    have hsq : (-1 : ZMod 3) * (-1) = 1 := by decide
    have h := congrArg (fun q : ZMod 3 => q * (-1) ^ level x) hfinal
    simpa only [mul_assoc, ← mul_pow, hsq, one_pow, mul_one, zero_mul] using h
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl <;> exact (by decide : ¬ ((_ : ℕ) : ZMod 3) = 0) hcast
  obtain ⟨ord,m',he,hweight⟩ := mark_run hl hrun
  have hmx : m' = x := by
    by_contra hne
    have hh := congrFun he m'
    simp [Pi.add_apply,pile,hne] at hh
  subst m'
  have hmass := congrArg (weight level) he
  simp only [weight_add,weight_pile,one_mul] at hmass
  rw [weight_pile,ho,hm,pow_zero,mul_one] at hweight
  have hh := Nat.mul_le_mul_right (2 ^ level x) hk3
  omega

end Generic

abbrev Vertex (n : ℕ) := Fin (2 * n)

-- The two positive directions are adjacent interior labels and wrapping
-- between 0 and the largest label; the edges are undirected.
def CycleAdj {n : ℕ} (a b : Vertex n) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
  (a.val = 0 ∧ b.val + 1 = 2 * n) ∨ (b.val = 0 ∧ a.val + 1 = 2 * n)

def radius {n : ℕ} (a : Vertex n) : ℕ := min a.val (2 * n - a.val)

lemma radial_cycle {n : ℕ} (hn : n ≥ 2) : Radial (@CycleAdj n) (@radius n) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  simp only [radius]
  rcases hab with h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega

def origin (n : ℕ) (hn : n ≥ 2) : Vertex n := ⟨0, by omega⟩
def antipode (n : ℕ) (hn : n ≥ 2) : Vertex n := ⟨n, by omega⟩

def witness (n : ℕ) (hn : n ≥ 2) : Config (Vertex n) :=
  pile (origin n hn) (2 * 2 ^ n - 3) + pile (antipode n hn) 1

theorem even_cycle_obstruction (n : ℕ) (hn : n ≥ 2) :
    ¬ Stacks CycleAdj (witness n hn) := by
  apply obstruction (radial_cycle hn) (origin n hn) (antipode n hn) _ n _ hn
  · simp [origin, radius]
  · simp only [antipode, radius]
    omega

def mass {V : Type*} [Fintype V] (c : Config V) : ℕ := ∑ x, c x

lemma mass_eq_weight {V : Type*} [Fintype V] (c : Config V) :
    mass c = weight (fun _ => 0) c := by simp [mass, weight]

@[simp] lemma mass_add {V : Type*} [Fintype V] (a b : Config V) :
    mass (a + b) = mass a + mass b := by simp [mass_eq_weight]

@[simp] lemma mass_pile {V : Type*} [Fintype V] [DecidableEq V] (x : V) (k : ℕ) :
    mass (pile x k) = k := by simp [mass_eq_weight]

lemma witness_mass (n : ℕ) (hn : n ≥ 2) :
    mass (witness n hn) = 2 * 2 ^ n - 2 := by
  have hpow : 2 ^ 1 ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  change 2 ≤ (2 : ℕ) ^ n at hpow
  simp only [witness, mass_add, mass_pile]
  omega

lemma exists_neighbor (n : ℕ) (hn : n ≥ 2) (x : Vertex n) :
    ∃ y, CycleAdj x y := by
  by_cases hx : x.val + 1 < 2 * n
  · exact ⟨⟨x.val + 1,hx⟩, Or.inl rfl⟩
  · have hh := x.isLt
    exact ⟨origin n hn, Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩))⟩

lemma next_of_gt (n : ℕ) (hn : n ≥ 2) {c : Config (Vertex n)} (hc : 2 * n < mass c) :
    ∃ b, Move CycleAdj c b ∧ mass c = mass b + 1 := by
  have hex : ∃ x, c x ≥ 2 := by
    by_contra! hx
    have hh : mass c ≤ ∑ _x : Vertex n, (1 : ℕ) :=
      Finset.sum_le_sum fun x _ => by have := hx x; omega
    simp at hh
    omega
  obtain ⟨x,hx⟩ := hex
  obtain ⟨r,hr⟩ := remove_pile hx
  obtain ⟨y,hy⟩ := exists_neighbor n hn x
  refine ⟨r + pile y 1, ⟨x,y,r,hy,hr,rfl⟩, ?_⟩
  simp [hr, Nat.add_assoc]

lemma all_singletons_lose (n t : ℕ) (ht : 2 ≤ t) (hb : t ≤ 2 * n) :
    ∃ c : Config (Vertex n), mass c = t ∧ ¬ Stacks CycleAdj c := by
  let c : Config (Vertex n) := fun x => if x.val < t then 1 else 0
  have hm : mass c = t := by
    unfold mass
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < t then (1 : ℕ) else 0)]
    have he : (Finset.range (2 * n)).filter (· < t) = Finset.range t := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [← Finset.card_filter, he, Finset.card_range]
  have hsmall (x : Vertex n) : c x ≤ 1 := by dsimp [c]; split <;> omega
  refine ⟨c,hm,?_⟩
  rintro ⟨x,k,_,h⟩
  rcases h.cases_head with he | ⟨b, ⟨u,v,r,huv,he,hb'⟩, hrest⟩
  · have hh := congrFun he x
    simp only [pile_pos] at hh
    have hk := hsmall x
    rw [hh] at hk
    have hmass := congrArg mass he
    simp only [hm,mass_pile] at hmass
    omega
  · have hh := congrFun he u
    simp only [Pi.add_apply,pile_pos] at hh
    have hu := hsmall u
    omega

lemma propagate_losing (n : ℕ) (hn : n ≥ 2) (t : ℕ) (ht : 2 * n ≤ t)
    {c : Config (Vertex n)} (hc : t ≤ mass c) (hl : ¬ Stacks CycleAdj c) :
    ∃ d : Config (Vertex n), mass d = t ∧ ¬ Stacks CycleAdj d := by
  generalize he : mass c - t = k
  induction k generalizing c with
  | zero => exact ⟨c,by omega,hl⟩
  | succ k ih =>
    obtain ⟨b,hb,hbm⟩ := next_of_gt n hn (c := c) (by omega)
    have hlose : ¬ Stacks CycleAdj b := by
      rintro ⟨x,k,hk,hx⟩
      exact hl ⟨x,k,hk,hx.head hb⟩
    exact ih (by omega) hlose (by omega)

-- Every nontrivial exact size below the proposed threshold has a loser.
theorem even_cycle_lower_bound (n : ℕ) (hn : n ≥ 2) (t : ℕ)
    (ht : 2 ≤ t) (hupper : t < 2 * 2 ^ n - 1) :
    ∃ c : Config (Vertex n), mass c = t ∧ ¬ Stacks CycleAdj c := by
  by_cases h : t ≤ 2 * n
  · exact all_singletons_lose n t ht h
  · exact propagate_losing n hn t (by omega) (c := witness n hn)
      (by rw [witness_mass]; omega) (even_cycle_obstruction n hn)

#print axioms even_cycle_obstruction
#print axioms even_cycle_lower_bound

end EvenStack
