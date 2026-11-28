import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Explicit cyclic mask, positive weak cover and proper-tiling obstruction.
Represent a cyclic point by its canonical residue. A list permutation of all residues
is precisely a proper tiling: the expanded translated tiles hit every residue once. -/
namespace PDWeakTiling
abbrev G := Fin 2700

def mask (second : Bool) : List Nat := do
  let i ← List.range 2
  let j ← List.range 3
  let k ← List.range 5
  return (if second then 450*i + 300*j + 576*k else 225*i + 100*j + 2880*k) % 900

def E : List G :=
  ((mask false).map (fun a => Fin.ofNat 2700 (3*a))) ++
  ((mask false).map (fun a => Fin.ofNat 2700 (3*a+1))) ++
  ((mask true).map (fun b => Fin.ofNat 2700 (3*b+2)))

theorem distinct_size : E.Nodup ∧ E.length = 90 := by native_decide

def W (n : Nat) : Nat :=
  match n.gcd 900 with
  | 1 | 2 | 4 => 10
  | 3 | 9 => 8
  | 15 | 75 => 12
  | 30 | 60 => 45
  | 90 => 60
  | 900 => 240
  | _ => 0

def scaled (n : G) : Nat := if n.val % 3 = 0 then W (n.val / 3) else 0

theorem anchor : scaled 0 = 240 := by decide

theorem convolution : ∀ t : G, (E.map (fun e => scaled (t-e))).sum = 240 := by native_decide

def translate (t : G) := E.map (fun e => e+t)
def zero4 (t : G) : Bool := t.val % 4 == 0

private theorem oneTile : ∀ t : G,
    (translate t).countP zero4 = 15 ∨ (translate t).countP zero4 = 45 := by native_decide

private theorem translateLength (t : G) : (translate t).length = 90 := by
  simpa [translate] using distinct_size.2

private theorem totalLength (B : List G) : (B.flatMap translate).length = 90*B.length := by
  induction B with
  | nil => rfl
  | cons b B ih => simp [translateLength, ih]; omega

private theorem totalClass (B : List G) :
    ∃ k : Nat, (B.flatMap translate).countP zero4 = 15*B.length + 30*k := by
  induction B with
  | nil => exact ⟨0, rfl⟩
  | cons b B ih =>
    obtain ⟨k,hk⟩ := ih
    simp only [List.flatMap_cons, List.countP_append, List.length_cons]
    rcases oneTile b with h | h
    · exact ⟨k, by omega⟩
    · exact ⟨k+1, by omega⟩

def ProperTile (B : List G) := (B.flatMap translate).Perm (List.finRange 2700)

theorem no_proper_complement : ¬ ∃ B, ProperTile B := by
  rintro ⟨B,hB⟩
  change (B.flatMap translate).Perm (List.finRange 2700) at hB
  have hl := hB.length_eq
  rw [totalLength, List.length_finRange] at hl
  have hc := List.Perm.countP_eq zero4 hB
  obtain ⟨k,hk⟩ := totalClass B
  have h675 : (List.finRange 2700).countP zero4 = 675 := by native_decide
  omega


/-! An integer Gram certificate. The eleven CRT/Ramanujan features are given
explicitly; their mathematical origin is not assumed in the proof. -/
def coefficient (i : Fin 11) : Nat :=
  #[7200, 1200, 1800, 240, 1200, 240, 300, 270, 300, 270, 300][i.val]!

def feature (i : Fin 11) (p : G) : Int :=
  if p.val % 3 ≠ 0 then 0 else
  let x := p.val / 3
  match i.val with
  | 0 => (1)
  | 1 => (1) + (if x % 2 = 0 then -2 else 0) + (if x % 5 = 0 then -5 else 0) + (if x % 10 = 0 then 10 else 0)
  | 2 => (1) + (if x % 3 = 0 then -3 else 0) + (if x % 5 = 0 then -5 else 0) + (if x % 15 = 0 then 15 else 0)
  | 3 => (if x % 3 = 0 then 3 else 0) + (if x % 6 = 0 then -6 else 0) + (if x % 9 = 0 then -9 else 0) + (if x % 18 = 0 then 18 else 0)
  | 4 => (-1) + (if x % 2 = 0 then 2 else 0) + (if x % 3 = 0 then 3 else 0) + (if x % 5 = 0 then 5 else 0) + (if x % 6 = 0 then -6 else 0) + (if x % 10 = 0 then -10 else 0) + (if x % 15 = 0 then -15 else 0) + (if x % 30 = 0 then 30 else 0)
  | 5 => (if x % 3 = 0 then -3 else 0) + (if x % 6 = 0 then 6 else 0) + (if x % 9 = 0 then 9 else 0) + (if x % 15 = 0 then 15 else 0) + (if x % 18 = 0 then -18 else 0) + (if x % 30 = 0 then -30 else 0) + (if x % 45 = 0 then -45 else 0) + (if x % 90 = 0 then 90 else 0)
  | 6 => (if x % 10 = 0 then 10 else 0) + (if x % 20 = 0 then -20 else 0) + (if x % 50 = 0 then -50 else 0) + (if x % 100 = 0 then 100 else 0)
  | 7 => (if x % 15 = 0 then 15 else 0) + (if x % 45 = 0 then -45 else 0) + (if x % 75 = 0 then -75 else 0) + (if x % 225 = 0 then 225 else 0)
  | 8 => (if x % 10 = 0 then -10 else 0) + (if x % 20 = 0 then 20 else 0) + (if x % 30 = 0 then 30 else 0) + (if x % 50 = 0 then 50 else 0) + (if x % 60 = 0 then -60 else 0) + (if x % 100 = 0 then -100 else 0) + (if x % 150 = 0 then -150 else 0) + (if x % 300 = 0 then 300 else 0)
  | 9 => (if x % 15 = 0 then -15 else 0) + (if x % 30 = 0 then 30 else 0) + (if x % 45 = 0 then 45 else 0) + (if x % 75 = 0 then 75 else 0) + (if x % 90 = 0 then -90 else 0) + (if x % 150 = 0 then -150 else 0) + (if x % 225 = 0 then -225 else 0) + (if x % 450 = 0 then 450 else 0)
  | _ => (if x % 30 = 0 then -30 else 0) + (if x % 60 = 0 then 60 else 0) + (if x % 90 = 0 then 90 else 0) + (if x % 150 = 0 then 150 else 0) + (if x % 180 = 0 then -180 else 0) + (if x % 300 = 0 then -300 else 0) + (if x % 450 = 0 then -450 else 0) + (if x % 900 = 0 then 900 else 0)

def table : Vector (Vector Int 2700) 11 := Vector.ofFn fun i => Vector.ofFn (feature i)
def u (i : Fin 11) (x : G) : Int := (table.get i).get x


theorem gramCertificate : ∀ t : G, 810000 * (scaled t : Int) =
    ∑ i : Fin 11, (coefficient i : Int) * ∑ k : G, u i (k+t) * u i k := by
  native_decide

section Gram
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
-- Rearrangement from stationary autocorrelation to an ordinary Gram matrix.
omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem shift_identity (f : G → K) (x y : G) :
    (∑ k : G, f (k+(x-y)) * f k) = ∑ k : G, f (k+x) * f (k+y) := by
  let g : G → K := fun k => f (k+(x-y)) * f k
  have h := Equiv.sum_comp (Equiv.addRight y) g
  change (∑ k : G, f (k+y+(x-y)) * f (k+y)) = _ at h
  have he (k : G) : k+y+(x-y) = k+x := by rw [add_assoc, add_sub_left_comm, sub_self, add_zero]
  simpa only [he] using h.symm

private theorem gram_nonneg (c : G → K) (f : G → K) :
    0 ≤ ∑ x : G, ∑ y : G, c x * c y * ∑ k : G, f (k+(x-y)) * f k := by
  simp_rw [shift_identity, Finset.mul_sum]
  have rearr (x y k : G) :
      c x * c y * (f (k+x) * f (k+y)) = (c x * f (k+x)) * (c y * f (k+y)) := by ring
  simp_rw [rearr]
  conv_rhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  apply mul_self_nonneg


def weight (t : G) : K := (scaled t : K) / 240

-- We keep the certificate as an explicit parameter to this generic argument.
private theorem fromCertificate
    (cert : ∀ t : G, 810000 * (scaled t : Int) =
      ∑ i : Fin 11, (coefficient i : Int) * ∑ k : G, u i (k+t) * u i k)
    (c : G → K) : 0 ≤ ∑ x : G, ∑ y : G, c x*c y*weight (x-y) := by
  have castCert (t : G) : 810000 * (scaled t : K) =
      ∑ i : Fin 11, (coefficient i : K) * ∑ k : G, (u i (k+t) : K) * u i k := by
    exact_mod_cast cert t
  have term (x y : G) : (194400000 : K) * (c x*c y*weight (x-y)) =
      ∑ i : Fin 11, (coefficient i : K) *
        (c x*c y * ∑ k : G, (u i (k+(x-y)) : K) * u i k) := by
    calc
      _ = (c x*c y)*(810000 * (scaled (x-y) : K)) := by unfold weight; ring
      _ = _ := by
        rw [castCert, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have p : (0 : K) < 194400000 := by norm_num
  apply (nonneg_of_mul_nonneg_right · p)
  simp_rw [Finset.mul_sum, term]
  conv_rhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  simp_rw [← Finset.mul_sum]
  exact mul_nonneg (Nat.cast_nonneg _) (gram_nonneg c (fun k => (u i k : K)))


omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_diff (f : G → K) :
    (∑ x : G, ∑ y : G, f (x-y)) = 2700 * ∑ x : G, f x := by
  rw [Finset.sum_comm]
  have shift (y : G) : (∑ x : G, f (x-y)) = ∑ x : G, f x := by
    simpa only [sub_eq_add_neg] using (Equiv.sum_comp (Equiv.addRight (-y)) f)
  simp_rw [shift]
  simp

/-- Fourier real part for every real/imaginary character pair satisfying the cosine
difference identity, in particular every sine/cosine frequency on this cyclic group. -/
private theorem fourier_from_pd (f c s : G → K)
    (pd : ∀ a : G → K, 0 ≤ ∑ x : G, ∑ y : G, a x*a y*f (x-y))
    (chi : ∀ x y, c (x-y) = c x * c y + s x * s y) :
    0 ≤ ∑ x : G, f x * c x := by
  have q := add_nonneg (pd c) (pd s)
  simp_rw [← Finset.sum_add_distrib, ← add_mul, ← chi, mul_comm (c _)] at q
  rw [sum_diff (fun t => f t * c t)] at q
  exact nonneg_of_mul_nonneg_right q (by norm_num : (0 : K) < 2700)


theorem positive_definite (a : G → K) :
    0 ≤ ∑ x : G, ∑ y : G, a x * a y * weight (x-y) := fromCertificate gramCertificate a

theorem weight_normalized : weight (K := K) 0 = 1 := by
  unfold weight
  rw [anchor]
  norm_num

theorem weight_nonnegative (x : G) : 0 ≤ weight (K := K) x :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem weight_convolution (t : G) : (E.map (fun e => weight (K := K) (t-e))).sum = 1 := by
  have h := congrArg (Nat.cast : Nat → K) (convolution t)
  rw [Nat.cast_list_sum, List.map_map] at h
  unfold weight
  simp only [div_eq_mul_inv]
  rw [List.sum_map_mul_right]
  change (E.map (fun e => (scaled (t-e) : K))).sum = (240 : K) at h
  rw [h]
  norm_num

theorem fourier_re_nonneg (c s : G → K)
    (h : ∀ x y, c (x-y) = c x * c y + s x * s y) :
    0 ≤ ∑ x : G, weight x * c x := fourier_from_pd weight c s positive_definite h

theorem scaled_even : ∀ t : G, scaled (-t) = scaled t := by native_decide

theorem fourier_im_zero (s : G → K) (h : ∀ x, s (-x) = -s x) :
    ∑ x : G, weight x * s x = 0 := by
  have hh := Equiv.sum_comp (Equiv.neg G) (fun x => weight x * s x)
  change (∑ x : G, weight (-x) * s (-x)) = _ at hh
  simp only [weight, scaled_even, h, mul_neg, Finset.sum_neg_distrib] at hh
  exact eq_zero_of_neg_eq hh

end Gram
#print axioms positive_definite
#print axioms no_proper_complement
#print axioms weight_convolution
end PDWeakTiling
