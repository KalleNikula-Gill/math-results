import LihWangScalar
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace LihWangOrderFour

set_option maxHeartbeats 0
set_option maxRecDepth 10000

def code (p : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (p 0, p 1, p 2, p 3)

def knownCodes : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) := [
  (0, 1, 2, 3),
  (0, 1, 3, 2),
  (0, 2, 1, 3),
  (0, 2, 3, 1),
  (0, 3, 1, 2),
  (0, 3, 2, 1),
  (1, 0, 2, 3),
  (1, 0, 3, 2),
  (1, 2, 0, 3),
  (1, 2, 3, 0),
  (1, 3, 0, 2),
  (1, 3, 2, 0),
  (2, 0, 1, 3),
  (2, 0, 3, 1),
  (2, 1, 0, 3),
  (2, 1, 3, 0),
  (2, 3, 0, 1),
  (2, 3, 1, 0),
  (3, 0, 1, 2),
  (3, 0, 2, 1),
  (3, 1, 0, 2),
  (3, 1, 2, 0),
  (3, 2, 0, 1),
  (3, 2, 1, 0)
]

theorem image_perm :
    Multiset.map code (Finset.univ : Finset (Equiv.Perm (Fin 4))).val = ↑knownCodes := by
  decide

theorem permanent_as_list {R : Type*} [CommSemiring R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.permanent = (knownCodes.map (fun (i,j,k,l) => M i 0 * (M j 1 * (M k 2 * (M l 3 * 1))))).sum := by
  let f : Fin 4 × Fin 4 × Fin 4 × Fin 4 → R :=
    fun (i,j,k,l) => M i 0 * (M j 1 * (M k 2 * (M l 3 * 1)))
  change M.permanent = (knownCodes.map f).sum
  rw [Matrix.permanent, Finset.sum_eq_multiset_sum]
  have hf : (fun σ : Equiv.Perm (Fin 4) => ∏ i : Fin 4, M (σ i) i) = f ∘ code := by
    funext p
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    rfl
  rw [hf, ← Multiset.map_map, image_perm]
  rfl

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

def centered (H : Mat4) : Prop :=
  (∀ r, ∑ c, H r c = 0) ∧ (∀ c, ∑ r, H r c = 0)

def V (H : Mat4) : ℝ := ∑ r, ∑ c, H r c ^ 2

def C (H : Mat4) : ℝ := ∑ r, ∑ c, H r c ^ 3

noncomputable def J : Mat4 := fun _ _ => 1 / 4

def doublyStochastic (A : Mat4) : Prop :=
  (∀ r c, 0 ≤ A r c) ∧ (∀ r, ∑ c, A r c = 1) ∧ (∀ c, ∑ r, A r c = 1)

theorem centered_sub (A : Mat4) (hA : doublyStochastic A) : centered (A - J) := by
  rcases hA with ⟨_, hr, hc⟩
  constructor
  · intro r
    simp [Matrix.sub_apply, J, Finset.sum_sub_distrib, hr]
  · intro c
    simp [Matrix.sub_apply, J, Finset.sum_sub_distrib, hc]

theorem moment_bound (A : Mat4) (hA : doublyStochastic A) :
    V (A - J)^2 ≤ V (A - J) + 4 * C (A - J) := by
  let H := A - J
  have hH : centered H := centered_sub A hA
  have hS : ∑ r, ∑ c, H r c = 0 := by simp [hH.1]
  have ha : ∀ r c, A r c = H r c + 1 / 4 := by
    intro r c
    change A r c = A r c - 1 / 4 + 1 / 4
    ring
  have hnn : ∀ r c, 0 ≤ (H r c + 1 / 4) * (4 * H r c - V H)^2 := by
    intro r c
    exact mul_nonneg (ha r c ▸ hA.1 r c) (sq_nonneg _)
  have hsum : 0 ≤ ∑ r, ∑ c, (H r c + 1 / 4) * (4 * H r c - V H)^2 :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => hnn r c
  have hpoly (x v : ℝ) : (x + 1 / 4) * (4 * x - v)^2 =
      16 * x^3 + (4 - 8*v) * x^2 + (v^2 - 2*v)*x + v^2 / 4 := by ring
  simp_rw [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hS] at hsum
  norm_num [Fintype.card_fin] at hsum
  change 0 ≤ 16 * C H + (4 - 8 * V H) * V H + _ at hsum
  change V H ^ 2 ≤ V H + 4 * C H
  linarith only [hsum]

def E0 (_H : Mat4) : ℝ :=
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1 +
  1

def E1 (H : Mat4) : ℝ :=
  H 0 0 +
  H 1 1 +
  H 2 2 +
  H 3 3 +
  H 0 0 +
  H 1 1 +
  H 3 2 +
  H 2 3 +
  H 0 0 +
  H 2 1 +
  H 1 2 +
  H 3 3 +
  H 0 0 +
  H 2 1 +
  H 3 2 +
  H 1 3 +
  H 0 0 +
  H 3 1 +
  H 1 2 +
  H 2 3 +
  H 0 0 +
  H 3 1 +
  H 2 2 +
  H 1 3 +
  H 1 0 +
  H 0 1 +
  H 2 2 +
  H 3 3 +
  H 1 0 +
  H 0 1 +
  H 3 2 +
  H 2 3 +
  H 1 0 +
  H 2 1 +
  H 0 2 +
  H 3 3 +
  H 1 0 +
  H 2 1 +
  H 3 2 +
  H 0 3 +
  H 1 0 +
  H 3 1 +
  H 0 2 +
  H 2 3 +
  H 1 0 +
  H 3 1 +
  H 2 2 +
  H 0 3 +
  H 2 0 +
  H 0 1 +
  H 1 2 +
  H 3 3 +
  H 2 0 +
  H 0 1 +
  H 3 2 +
  H 1 3 +
  H 2 0 +
  H 1 1 +
  H 0 2 +
  H 3 3 +
  H 2 0 +
  H 1 1 +
  H 3 2 +
  H 0 3 +
  H 2 0 +
  H 3 1 +
  H 0 2 +
  H 1 3 +
  H 2 0 +
  H 3 1 +
  H 1 2 +
  H 0 3 +
  H 3 0 +
  H 0 1 +
  H 1 2 +
  H 2 3 +
  H 3 0 +
  H 0 1 +
  H 2 2 +
  H 1 3 +
  H 3 0 +
  H 1 1 +
  H 0 2 +
  H 2 3 +
  H 3 0 +
  H 1 1 +
  H 2 2 +
  H 0 3 +
  H 3 0 +
  H 2 1 +
  H 0 2 +
  H 1 3 +
  H 3 0 +
  H 2 1 +
  H 1 2 +
  H 0 3

def E2 (H : Mat4) : ℝ :=
  H 0 0 * H 1 1 +
  H 0 0 * H 2 2 +
  H 0 0 * H 3 3 +
  H 1 1 * H 2 2 +
  H 1 1 * H 3 3 +
  H 2 2 * H 3 3 +
  H 0 0 * H 1 1 +
  H 0 0 * H 3 2 +
  H 0 0 * H 2 3 +
  H 1 1 * H 3 2 +
  H 1 1 * H 2 3 +
  H 3 2 * H 2 3 +
  H 0 0 * H 2 1 +
  H 0 0 * H 1 2 +
  H 0 0 * H 3 3 +
  H 2 1 * H 1 2 +
  H 2 1 * H 3 3 +
  H 1 2 * H 3 3 +
  H 0 0 * H 2 1 +
  H 0 0 * H 3 2 +
  H 0 0 * H 1 3 +
  H 2 1 * H 3 2 +
  H 2 1 * H 1 3 +
  H 3 2 * H 1 3 +
  H 0 0 * H 3 1 +
  H 0 0 * H 1 2 +
  H 0 0 * H 2 3 +
  H 3 1 * H 1 2 +
  H 3 1 * H 2 3 +
  H 1 2 * H 2 3 +
  H 0 0 * H 3 1 +
  H 0 0 * H 2 2 +
  H 0 0 * H 1 3 +
  H 3 1 * H 2 2 +
  H 3 1 * H 1 3 +
  H 2 2 * H 1 3 +
  H 1 0 * H 0 1 +
  H 1 0 * H 2 2 +
  H 1 0 * H 3 3 +
  H 0 1 * H 2 2 +
  H 0 1 * H 3 3 +
  H 2 2 * H 3 3 +
  H 1 0 * H 0 1 +
  H 1 0 * H 3 2 +
  H 1 0 * H 2 3 +
  H 0 1 * H 3 2 +
  H 0 1 * H 2 3 +
  H 3 2 * H 2 3 +
  H 1 0 * H 2 1 +
  H 1 0 * H 0 2 +
  H 1 0 * H 3 3 +
  H 2 1 * H 0 2 +
  H 2 1 * H 3 3 +
  H 0 2 * H 3 3 +
  H 1 0 * H 2 1 +
  H 1 0 * H 3 2 +
  H 1 0 * H 0 3 +
  H 2 1 * H 3 2 +
  H 2 1 * H 0 3 +
  H 3 2 * H 0 3 +
  H 1 0 * H 3 1 +
  H 1 0 * H 0 2 +
  H 1 0 * H 2 3 +
  H 3 1 * H 0 2 +
  H 3 1 * H 2 3 +
  H 0 2 * H 2 3 +
  H 1 0 * H 3 1 +
  H 1 0 * H 2 2 +
  H 1 0 * H 0 3 +
  H 3 1 * H 2 2 +
  H 3 1 * H 0 3 +
  H 2 2 * H 0 3 +
  H 2 0 * H 0 1 +
  H 2 0 * H 1 2 +
  H 2 0 * H 3 3 +
  H 0 1 * H 1 2 +
  H 0 1 * H 3 3 +
  H 1 2 * H 3 3 +
  H 2 0 * H 0 1 +
  H 2 0 * H 3 2 +
  H 2 0 * H 1 3 +
  H 0 1 * H 3 2 +
  H 0 1 * H 1 3 +
  H 3 2 * H 1 3 +
  H 2 0 * H 1 1 +
  H 2 0 * H 0 2 +
  H 2 0 * H 3 3 +
  H 1 1 * H 0 2 +
  H 1 1 * H 3 3 +
  H 0 2 * H 3 3 +
  H 2 0 * H 1 1 +
  H 2 0 * H 3 2 +
  H 2 0 * H 0 3 +
  H 1 1 * H 3 2 +
  H 1 1 * H 0 3 +
  H 3 2 * H 0 3 +
  H 2 0 * H 3 1 +
  H 2 0 * H 0 2 +
  H 2 0 * H 1 3 +
  H 3 1 * H 0 2 +
  H 3 1 * H 1 3 +
  H 0 2 * H 1 3 +
  H 2 0 * H 3 1 +
  H 2 0 * H 1 2 +
  H 2 0 * H 0 3 +
  H 3 1 * H 1 2 +
  H 3 1 * H 0 3 +
  H 1 2 * H 0 3 +
  H 3 0 * H 0 1 +
  H 3 0 * H 1 2 +
  H 3 0 * H 2 3 +
  H 0 1 * H 1 2 +
  H 0 1 * H 2 3 +
  H 1 2 * H 2 3 +
  H 3 0 * H 0 1 +
  H 3 0 * H 2 2 +
  H 3 0 * H 1 3 +
  H 0 1 * H 2 2 +
  H 0 1 * H 1 3 +
  H 2 2 * H 1 3 +
  H 3 0 * H 1 1 +
  H 3 0 * H 0 2 +
  H 3 0 * H 2 3 +
  H 1 1 * H 0 2 +
  H 1 1 * H 2 3 +
  H 0 2 * H 2 3 +
  H 3 0 * H 1 1 +
  H 3 0 * H 2 2 +
  H 3 0 * H 0 3 +
  H 1 1 * H 2 2 +
  H 1 1 * H 0 3 +
  H 2 2 * H 0 3 +
  H 3 0 * H 2 1 +
  H 3 0 * H 0 2 +
  H 3 0 * H 1 3 +
  H 2 1 * H 0 2 +
  H 2 1 * H 1 3 +
  H 0 2 * H 1 3 +
  H 3 0 * H 2 1 +
  H 3 0 * H 1 2 +
  H 3 0 * H 0 3 +
  H 2 1 * H 1 2 +
  H 2 1 * H 0 3 +
  H 1 2 * H 0 3

def E3 (H : Mat4) : ℝ :=
  H 0 0 * H 1 1 * H 2 2 +
  H 0 0 * H 1 1 * H 3 3 +
  H 0 0 * H 2 2 * H 3 3 +
  H 1 1 * H 2 2 * H 3 3 +
  H 0 0 * H 1 1 * H 3 2 +
  H 0 0 * H 1 1 * H 2 3 +
  H 0 0 * H 3 2 * H 2 3 +
  H 1 1 * H 3 2 * H 2 3 +
  H 0 0 * H 2 1 * H 1 2 +
  H 0 0 * H 2 1 * H 3 3 +
  H 0 0 * H 1 2 * H 3 3 +
  H 2 1 * H 1 2 * H 3 3 +
  H 0 0 * H 2 1 * H 3 2 +
  H 0 0 * H 2 1 * H 1 3 +
  H 0 0 * H 3 2 * H 1 3 +
  H 2 1 * H 3 2 * H 1 3 +
  H 0 0 * H 3 1 * H 1 2 +
  H 0 0 * H 3 1 * H 2 3 +
  H 0 0 * H 1 2 * H 2 3 +
  H 3 1 * H 1 2 * H 2 3 +
  H 0 0 * H 3 1 * H 2 2 +
  H 0 0 * H 3 1 * H 1 3 +
  H 0 0 * H 2 2 * H 1 3 +
  H 3 1 * H 2 2 * H 1 3 +
  H 1 0 * H 0 1 * H 2 2 +
  H 1 0 * H 0 1 * H 3 3 +
  H 1 0 * H 2 2 * H 3 3 +
  H 0 1 * H 2 2 * H 3 3 +
  H 1 0 * H 0 1 * H 3 2 +
  H 1 0 * H 0 1 * H 2 3 +
  H 1 0 * H 3 2 * H 2 3 +
  H 0 1 * H 3 2 * H 2 3 +
  H 1 0 * H 2 1 * H 0 2 +
  H 1 0 * H 2 1 * H 3 3 +
  H 1 0 * H 0 2 * H 3 3 +
  H 2 1 * H 0 2 * H 3 3 +
  H 1 0 * H 2 1 * H 3 2 +
  H 1 0 * H 2 1 * H 0 3 +
  H 1 0 * H 3 2 * H 0 3 +
  H 2 1 * H 3 2 * H 0 3 +
  H 1 0 * H 3 1 * H 0 2 +
  H 1 0 * H 3 1 * H 2 3 +
  H 1 0 * H 0 2 * H 2 3 +
  H 3 1 * H 0 2 * H 2 3 +
  H 1 0 * H 3 1 * H 2 2 +
  H 1 0 * H 3 1 * H 0 3 +
  H 1 0 * H 2 2 * H 0 3 +
  H 3 1 * H 2 2 * H 0 3 +
  H 2 0 * H 0 1 * H 1 2 +
  H 2 0 * H 0 1 * H 3 3 +
  H 2 0 * H 1 2 * H 3 3 +
  H 0 1 * H 1 2 * H 3 3 +
  H 2 0 * H 0 1 * H 3 2 +
  H 2 0 * H 0 1 * H 1 3 +
  H 2 0 * H 3 2 * H 1 3 +
  H 0 1 * H 3 2 * H 1 3 +
  H 2 0 * H 1 1 * H 0 2 +
  H 2 0 * H 1 1 * H 3 3 +
  H 2 0 * H 0 2 * H 3 3 +
  H 1 1 * H 0 2 * H 3 3 +
  H 2 0 * H 1 1 * H 3 2 +
  H 2 0 * H 1 1 * H 0 3 +
  H 2 0 * H 3 2 * H 0 3 +
  H 1 1 * H 3 2 * H 0 3 +
  H 2 0 * H 3 1 * H 0 2 +
  H 2 0 * H 3 1 * H 1 3 +
  H 2 0 * H 0 2 * H 1 3 +
  H 3 1 * H 0 2 * H 1 3 +
  H 2 0 * H 3 1 * H 1 2 +
  H 2 0 * H 3 1 * H 0 3 +
  H 2 0 * H 1 2 * H 0 3 +
  H 3 1 * H 1 2 * H 0 3 +
  H 3 0 * H 0 1 * H 1 2 +
  H 3 0 * H 0 1 * H 2 3 +
  H 3 0 * H 1 2 * H 2 3 +
  H 0 1 * H 1 2 * H 2 3 +
  H 3 0 * H 0 1 * H 2 2 +
  H 3 0 * H 0 1 * H 1 3 +
  H 3 0 * H 2 2 * H 1 3 +
  H 0 1 * H 2 2 * H 1 3 +
  H 3 0 * H 1 1 * H 0 2 +
  H 3 0 * H 1 1 * H 2 3 +
  H 3 0 * H 0 2 * H 2 3 +
  H 1 1 * H 0 2 * H 2 3 +
  H 3 0 * H 1 1 * H 2 2 +
  H 3 0 * H 1 1 * H 0 3 +
  H 3 0 * H 2 2 * H 0 3 +
  H 1 1 * H 2 2 * H 0 3 +
  H 3 0 * H 2 1 * H 0 2 +
  H 3 0 * H 2 1 * H 1 3 +
  H 3 0 * H 0 2 * H 1 3 +
  H 2 1 * H 0 2 * H 1 3 +
  H 3 0 * H 2 1 * H 1 2 +
  H 3 0 * H 2 1 * H 0 3 +
  H 3 0 * H 1 2 * H 0 3 +
  H 2 1 * H 1 2 * H 0 3


theorem permanent_expand (H : Mat4) (s : ℝ) :
    (J + s • H).permanent =
      E0 H / 256 + s * E1 H / 64 + s^2 * E2 H / 16 +
        s^3 * E3 H / 4 + s^4 * H.permanent := by
  rw [permanent_as_list, permanent_as_list H]
  simp only [knownCodes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E0, E1, E2, E3,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J]
  ring

theorem E0_centered (H : Mat4) :
    E0 H = 24 := by
  unfold E0
  ring

theorem E1_centered (H : Mat4) (hH : centered H) :
    E1 H = 0 := by
  rcases hH with ⟨hr,hc⟩
  have h03 : H 0 3 = -(H 0 0 + H 0 1 + H 0 2) := by
    have h := hr 0
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h13 : H 1 3 = -(H 1 0 + H 1 1 + H 1 2) := by
    have h := hr 1
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h23 : H 2 3 = -(H 2 0 + H 2 1 + H 2 2) := by
    have h := hr 2
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h30 : H 3 0 = -(H 0 0 + H 1 0 + H 2 0) := by
    have h := hc 0
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h31 : H 3 1 = -(H 0 1 + H 1 1 + H 2 1) := by
    have h := hc 1
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h32 : H 3 2 = -(H 0 2 + H 1 2 + H 2 2) := by
    have h := hc 2
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h33 : H 3 3 = -(H 0 3 + H 1 3 + H 2 3) := by
    have h := hc 3
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  unfold E1
  simp only [h30,h31,h32,h33,h03,h13,h23]
  ring

theorem E2_centered (H : Mat4) (hH : centered H) :
    E2 H = V H := by
  rcases hH with ⟨hr,hc⟩
  have h03 : H 0 3 = -(H 0 0 + H 0 1 + H 0 2) := by
    have h := hr 0
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h13 : H 1 3 = -(H 1 0 + H 1 1 + H 1 2) := by
    have h := hr 1
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h23 : H 2 3 = -(H 2 0 + H 2 1 + H 2 2) := by
    have h := hr 2
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h30 : H 3 0 = -(H 0 0 + H 1 0 + H 2 0) := by
    have h := hc 0
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h31 : H 3 1 = -(H 0 1 + H 1 1 + H 2 1) := by
    have h := hc 1
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h32 : H 3 2 = -(H 0 2 + H 1 2 + H 2 2) := by
    have h := hc 2
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h33 : H 3 3 = -(H 0 3 + H 1 3 + H 2 3) := by
    have h := hc 3
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  unfold E2
  simp only [V, Fin.sum_univ_four]
  simp only [h30,h31,h32,h33,h03,h13,h23]
  ring

theorem E3_centered (H : Mat4) (hH : centered H) :
    E3 H = (2 / 3) * C H := by
  rcases hH with ⟨hr,hc⟩
  have h03 : H 0 3 = -(H 0 0 + H 0 1 + H 0 2) := by
    have h := hr 0
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h13 : H 1 3 = -(H 1 0 + H 1 1 + H 1 2) := by
    have h := hr 1
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h23 : H 2 3 = -(H 2 0 + H 2 1 + H 2 2) := by
    have h := hr 2
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h30 : H 3 0 = -(H 0 0 + H 1 0 + H 2 0) := by
    have h := hc 0
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h31 : H 3 1 = -(H 0 1 + H 1 1 + H 2 1) := by
    have h := hc 1
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h32 : H 3 2 = -(H 0 2 + H 1 2 + H 2 2) := by
    have h := hc 2
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  have h33 : H 3 3 = -(H 0 3 + H 1 3 + H 2 3) := by
    have h := hc 3
    simp only [Fin.sum_univ_four] at h
    linarith only [h]
  unfold E3
  simp only [C, Fin.sum_univ_four]
  simp only [h30,h31,h32,h33,h03,h13,h23]
  ring


theorem centered_permanent_expand (H : Mat4) (hH : centered H) (s : ℝ) :
    (J + s • H).permanent =
      24 / 256 + V H * s^2 / 16 + C H * s^3 / 6 + H.permanent * s^4 := by
  rw [permanent_expand, E0_centered, E1_centered H hH,
    E2_centered H hH, E3_centered H hH]
  ring

theorem lih_wang_order_four_of_quartic (A : Mat4) (hA : doublyStochastic A)
    (quartic : ∀ H : Mat4, centered H → -(V H)^2 / 28 ≤ H.permanent)
    (α : ℝ) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1) :
    (α • J + (1 - α) • A).permanent ≤
      α * J.permanent + (1 - α) * A.permanent := by
  let H := A - J
  have hH : centered H := centered_sub A hA
  have hmix : α • J + (1 - α) • A = J + (1 - α) • H := by
    apply Matrix.ext
    intro r c
    change α * (1/4) + (1 - α) * A r c = 1/4 + (1 - α) * (A r c - 1/4)
    ring
  have hA' : J + (1 : ℝ) • H = A := by
    rw [one_smul, add_comm]
    exact sub_add_cancel A J
  have hJ : J + (0 : ℝ) • H = J := by simp
  have m := centered_permanent_expand H hH (1 - α)
  have a := centered_permanent_expand H hH 1
  have j := centered_permanent_expand H hH 0
  rw [hA'] at a
  rw [hJ] at j
  rw [hmix, m, a, j]
  have hV : 0 ≤ V H := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg _
  have gap := scalar_permanent_gap (1 - α) (V H) (C H) H.permanent
    (by linarith) (by linarith) hV (moment_bound A hA) (quartic H hH)
  linarith only [gap]

end LihWangOrderFour
#print axioms LihWangOrderFour.lih_wang_order_four_of_quartic
#print axioms LihWangOrderFour.moment_bound
#print axioms LihWangOrderFour.centered_permanent_expand
