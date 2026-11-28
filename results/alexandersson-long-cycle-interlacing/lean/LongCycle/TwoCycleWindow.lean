import LongCycle.PoleProduct
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
namespace LongCycle.TwoCycle
open scoped BigOperators

/-- The symmetric coefficient of an ordered pair of lengths k+i, k+d-i. -/
def weight (k d i : ℕ) : ℝ :=
  (1/((k+i:ℕ):ℝ)+1/((k+(d-i):ℕ):ℝ))/2

def weightSum (k d : ℕ) : ℝ := ∑ i ∈ Finset.range (d+1), weight k d i

theorem weight_nonneg (k d i : ℕ) : 0 ≤ weight k d i := by unfold weight; positivity

theorem weight_reflect {i d : ℕ} (hi : i≤d) (k : ℕ) :
    weight k d (d-i) = weight k d i := by
  rw [weight,weight,show d-(d-i)=i by omega]
  ring

theorem reflect_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (d : ℕ) :
    ∑ i ∈ Finset.range (d+1), f (d-i) = ∑ i ∈ Finset.range (d+1), f i := by
  simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (d+1)

theorem weightSum_eq (k d : ℕ) :
    weightSum k d = ∑ i ∈ Finset.range (d+1), 1/((k+i:ℕ):ℝ) := by
  simp only [weightSum,weight,← Finset.sum_div,Finset.sum_add_distrib]
  rw [reflect_sum (fun i => 1/((k+i:ℕ):ℝ)) d]
  ring

theorem weight_decreases {k d i : ℕ} (hk : 0<k) (hi : i≤d) :
    weight k (d+1) i ≤ weight k d i := by
  have h : 1/((k+(d+1-i):ℕ):ℝ) ≤ 1/((k+(d-i):ℕ):ℝ) := by
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0<k+(d-i) by omega)
    · exact_mod_cast (show k+(d-i)≤k+(d+1-i) by omega)
  unfold weight
  linarith

/-- The loss in old weights plus the entering endpoint weight is exactly 1/k. -/
theorem weight_variation (k d : ℕ) :
    (∑ i ∈ Finset.range (d+1), (weight k d i - weight k (d+1) i)) +
       weight k (d+1) (d+1) = 1/(k:ℝ) := by
  rw [Finset.sum_sub_distrib]
  have hu : (∑ i ∈ Finset.range (d+1), weight k (d+1) i) + weight k (d+1) (d+1)
      = weightSum k (d+1) := (Finset.sum_range_succ ..).symm
  have ht : weightSum k (d+1) = weightSum k d + 1/((k+(d+1):ℕ):ℝ) := by
    simp only [weightSum_eq,Finset.sum_range_succ]
  have he : 2*weight k (d+1) (d+1)=1/((k+(d+1):ℕ):ℝ)+1/(k:ℝ) := by simp [weight]; ring
  change weightSum k d - _ + _ = _
  linarith only [hu,ht,he]

/-- The harmonic mass is bounded by 3/4+1/(4k), via the secant on [1,2]. -/
theorem weightSum_bound {k d : ℕ} (hk : 5≤k) (hd : d<k) : weightSum k d ≤ 4/5 := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have k5 : (5:ℝ) ≤ k := by exact_mod_cast hk
  rw [weightSum_eq]
  have hsub : Finset.range (d+1) ⊆ Finset.range k := Finset.range_mono (by omega)
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity))
  let v (i : ℕ) : ℝ := (2*(k:ℝ)-i)/(2*(k:ℝ)^2)
  have h : (∑ i ∈ Finset.range k, 1/((k+i:ℕ):ℝ)) ≤ ∑ i ∈ Finset.range k, v i := by
    apply Finset.sum_le_sum
    intro i hi
    have ip : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have ik : (i:ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    dsimp [v]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg ip (sub_nonneg.mpr ik)]
  refine h.trans ?_
  have hs : 2 * ∑ i ∈ Finset.range k, (i:ℝ) = (k:ℝ)*((k:ℝ)-1) := by
    have hk1 : 1≤k := by omega
    rw [← Nat.cast_sum,← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_mul,Nat.mul_comm 2,Finset.sum_range_id_mul_two]
    push_cast [Nat.cast_sub hk1]
    ring
  simp only [v,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hs,mul_nonneg kp.le (show 0≤(k:ℝ)-5 by linarith)]

/-- In the entire one- and two-cycle window the normalized coefficient is
a single pole sum plus a symmetric convolution of two single-cycle sums. -/
theorem angular_window_through_three {k d : ℕ} (hk : 3≤k) (hd : d≤k) {s : ℝ} (hs : 0≤s) :
    ((2*k+d:ℕ):ℂ)*(angularValue (2*k+d) k s:ℂ) = polePowerSum s (2*k+d) +
      ∑ i ∈ Finset.range (d+1), (weight k d i : ℂ)*polePowerSum s (k+i)*polePowerSum s (k+(d-i)) +
      (if d=k then polePowerSum s k^3/(2*(k:ℂ)^2) else 0) := by
  let n := 2*k+d-1
  let S := polePowerSum s
  let t (j : ℕ) := (if k≤j+1 then S (j+1) else 0) * (angularValue (n-j) k s:ℂ)
  have hn : n+1=2*k+d := by dsimp [n]; omega
  have ts : t n = S (n+1) := by simp [t,angularValue_empty,show k≤n+1 by omega]
  have small : Finset.Ico (k-1) (k+d) ⊆ Finset.range n := by
    intro i hi
    have := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (by dsimp [n]; omega)
  have outside : ∑ j ∈ Finset.range n, t j = ∑ j ∈ Finset.Ico (k-1) (k+d), t j := by
    apply (Finset.sum_subset small ?_).symm
    intro j hj hnot
    have hm := Finset.mem_range.mp hj
    simp only [Finset.mem_Ico] at hnot
    by_cases low : k≤j+1
    · have hz := angularValue_short (show 0<n-j by omega) (show n-j<k by dsimp [n] at *; omega) s
      simp [t,hz]
    · simp [t,low]
  let A (i : ℕ) := S (k+i)*S (k+(d-i))/((k+(d-i):ℕ):ℂ)
  let extra := S k^3/(2*(k:ℂ)^2)
  have summand (i : ℕ) (hi : i≤d) : t (k-1+i)=A i+(if d=k ∧ i=0 then extra else 0) := by
    have h1 : k-1+i+1=k+i := by omega
    have hc : n-(k-1+i)=k+(d-i) := by dsimp [n]; omega
    have hp : 0 < k+(d-i) := by omega
    have nz : ((k+(d-i):ℕ):ℂ)≠0 := by exact_mod_cast hp.ne'
    by_cases edge : d=k ∧ i=0
    · rw [if_pos edge]
      obtain ⟨rfl,rfl⟩ := edge
      have ht := angular_two_cycle_transition hk hs
      have nz' : (d:ℂ)≠0 := by exact_mod_cast (by omega : d≠0)
      simp only [t,A,extra,hc,h1]
      simp only [add_zero,Nat.sub_zero,show d+d=2*d by omega,if_pos (le_refl d)]
      change S d * (angularValue (2*d) d s:ℂ) = S d * S (2*d) / ((2*d:ℕ):ℂ) + S d^3/(2*(d:ℂ)^2)
      push_cast
      field_simp [nz']
      dsimp only [S]
      field_simp [nz'] at ht
      linear_combination polePowerSum s d*ht
    rw [if_neg edge,add_zero]
    have one := angular_single_cycle hk (show k≤k+(d-i) by omega) (show k+(d-i)<2*k by omega) hs
    dsimp only [t,A]
    rw [if_pos (by omega),h1,hc]
    field_simp [nz]
    dsimp only [S]
    linear_combination polePowerSum s (k+i)*one
  have hsum : ∑ j ∈ Finset.range n, t j = (∑ i ∈ Finset.range (d+1), A i) + (if d=k then extra else 0) := by
    rw [outside,Finset.sum_Ico_eq_sum_range,show k+d-(k-1)=d+1 by omega]
    rw [Finset.sum_congr rfl (fun i hi => summand i (by have := Finset.mem_range.mp hi; omega)),Finset.sum_add_distrib]
    by_cases eq : d=k <;> simp [eq,Finset.sum_ite_eq']
  have hA :
      ∑ i ∈ Finset.range (d+1), (weight k d i:ℂ)*S (k+i)*S (k+(d-i)) =
      ∑ i ∈ Finset.range (d+1), A i := by
    calc
      _ = ∑ i ∈ Finset.range (d+1), (A i + A (d-i))/2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [weight,A,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
          Complex.ofReal_natCast,Complex.ofReal_ofNat,show d-(d-i)=i by omega]
        ring
      _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib,reflect_sum A d]; ring
  rw [←hn,Nat.cast_succ,mul_comm,angular_pole_recurrence hk hs n]
  change ∑ j ∈ Finset.range (n+1), t j = S (n+1)+_+(if d=k then extra else 0)
  rw [Finset.sum_range_succ,hsum,ts,hA]
  ring

/-- Below weight 3k there is no three-cycle contribution. -/
theorem angular_two_cycle_window {k d : ℕ} (hk : 3≤k) (hd : d<k) {s : ℝ} (hs : 0≤s) :
    ((2*k+d:ℕ):ℂ)*(angularValue (2*k+d) k s:ℂ) = polePowerSum s (2*k+d) +
      ∑ i ∈ Finset.range (d+1), (weight k d i : ℂ)*polePowerSum s (k+i)*polePowerSum s (k+(d-i)) := by
  simpa [hd.ne] using angular_window_through_three hk hd.le hs

end LongCycle.TwoCycle

