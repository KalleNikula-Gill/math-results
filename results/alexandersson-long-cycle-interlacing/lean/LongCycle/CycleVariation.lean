import LongCycle.CycleProbability
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace LongCycle
open scoped BigOperators

def cycleDelta (k v : ℕ) : ℝ := cycleProbability k v-cycleProbability k (v-1)

def variation (k t N : ℕ) : ℝ := ∑ i ∈ Finset.range N, |cycleDelta k (t+i)|

theorem cycleDelta_recurrence {k v : ℕ} (hk : 3≤k) (hv : 2*k≤v) :
    (v:ℝ)*cycleDelta k v = -∑ j ∈ Finset.range (k-1), cycleDelta k (v-k+1+j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  have h := probability_recurrence k m hk (by omega)
  have tel := Finset.sum_range_sub (fun j => cycleProbability k (m+1-k+j)) (k-1)
  simp only [add_zero] at tel
  rw [show m+1-k+(k-1)=m by omega] at tel
  have e (j : ℕ) : cycleDelta k (m+1-k+1+j) =
      cycleProbability k (m+1-k+(j+1))-cycleProbability k (m+1-k+j) := by
    unfold cycleDelta
    rw [show m+1-k+1+j-1=m+1-k+j by omega,show m+1-k+1+j=m+1-k+(j+1) by omega]
  change ((m+1:ℕ):ℝ)*cycleDelta k (m+1) = -∑ j ∈ Finset.range (k-1), cycleDelta k (m+1-k+1+j)
  simp_rw [e]
  rw [tel,cycleDelta,Nat.add_sub_cancel,Nat.cast_succ]
  linarith only [h]

theorem variation_add (k t M N : ℕ) :
    variation k t (M+N) = variation k t M + variation k (t+M) N := by
  simp only [variation,Finset.sum_range_add,add_assoc]

theorem variation_subinterval (k t a b N : ℕ) (h : a+b ≤ N) :
    variation k (t+a) b ≤ variation k t N := by
  have vpos (x n : ℕ) : 0 ≤ variation k x n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [show N=a+(b+(N-(a+b))) by omega,variation_add,variation_add]
  linarith only [vpos t a,vpos (t+a+b) (N-(a+b))]

/-- A finite double sum counts each old difference at most k−1 times. -/
theorem variation_window {k t : ℕ} (hk : 3≤k) (ht : 2*k≤t) (N : ℕ) :
    (t:ℝ)*variation k t N ≤ ((k-1:ℕ):ℝ)*variation k (t-k+1) (k-1+N) := by
  have bound (i : ℕ) : (t:ℝ)*|cycleDelta k (t+i)| ≤
      ∑ j ∈ Finset.range (k-1), |cycleDelta k (t-k+1+j+i)| := by
    have rel := congrArg abs (cycleDelta_recurrence hk (show 2*k≤t+i by omega))
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (t+i) : 0≤((t+i:ℕ):ℝ)),abs_neg] at rel
    calc
      _ ≤ ((t+i:ℕ):ℝ)*|cycleDelta k (t+i)| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right t i)) (abs_nonneg _)
      _ = _ := rel
      _ ≤ ∑ j ∈ Finset.range (k-1), |cycleDelta k (t+i-k+1+j)| := Finset.abs_sum_le_sum_abs ..
      _ = _ := by apply Finset.sum_congr rfl; intro j _; congr 2; omega
  calc
    _ = ∑ i ∈ Finset.range N, (t:ℝ)*|cycleDelta k (t+i)| := by rw [variation,Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => bound i
    _ = ∑ j ∈ Finset.range (k-1), variation k (t-k+1+j) N := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ _j ∈ Finset.range (k-1), variation k (t-k+1) (k-1+N) :=
      Finset.sum_le_sum fun j hj => variation_subinterval k _ _ _ _ (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp

theorem variation_initial {k : ℕ} (hk : 3≤k) :
    variation k (k+1) (k-1) = 1/(k:ℝ)-1/((2*k-1:ℕ):ℝ) := by
  have diff (i : ℕ) (hi : i<k-1) : |cycleDelta k (k+1+i)| = -(
      (1:ℝ)/((k+(i+1):ℕ):ℝ)-1/((k+i:ℕ):ℝ)) := by
    have e₁ : k+1+i=k+(i+1) := by omega
    have e₀ : k+1+i-1=k+i := by omega
    have leq : (1:ℝ)/((k+(i+1):ℕ):ℝ) ≤ 1/((k+i:ℕ):ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (show 0<k+i by omega)) (by exact_mod_cast (show k+i≤k+(i+1) by omega))
    rw [cycleDelta,e₀,e₁,single_probability hk (by omega) (by omega),single_probability hk (by omega) (by omega),abs_of_nonpos (sub_nonpos.mpr leq)]
  rw [variation,Finset.sum_congr rfl (fun i hi => diff i (Finset.mem_range.mp hi)),
    Finset.sum_neg_distrib,Finset.sum_range_sub (fun i => (1:ℝ)/((k+i:ℕ):ℝ)),add_zero,
    show k+(k-1)=2*k-1 by omega]
  ring

theorem variation_start_bound {k : ℕ} (hk : 3≤k) : (k:ℝ)*variation k (k+1) (k-1) ≤ 1/2 := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have v := one_div_le_one_div_of_le (by exact_mod_cast (show 0<2*k-1 by omega) : (0:ℝ)<((2*k-1:ℕ):ℝ))
      (by exact_mod_cast (show 2*k-1≤2*k by omega) : ((2*k-1:ℕ):ℝ) ≤ 2*k)
  rw [variation_initial hk]
  calc
    _ ≤ (k:ℝ)*(1/k-1/(2*k)) := mul_le_mul_of_nonneg_left (sub_le_sub_left v _) kp.le
    _ = _ := by field_simp; ring

theorem variation_two {k : ℕ} (hk : 3≤k) (N : ℕ) :
    (k:ℝ)*variation k (2*k) N ≤ 1/2 := by
  have h := variation_window hk (le_refl (2*k)) N
  rw [show 2*k-k+1=k+1 by omega,variation_add,show k+1+(k-1)=2*k by omega] at h
  push_cast [Nat.cast_sub (by omega : 1≤k)] at h
  have init := variation_start_bound hk
  have vpos (x n : ℕ) : 0 ≤ variation k x n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith only [h,init,vpos (k+1) (k-1),vpos (2*k) N]

theorem variation_factorial_finite {k : ℕ} (hk : 3≤k) (p : ℕ) (hp : 2≤p) (N : ℕ) :
    (k:ℝ)*variation k (p*k) N ≤ 1/(p.factorial:ℝ) := by
  induction p, hp using Nat.le_induction generalizing N with
  | base => simpa using variation_two hk N
  | succ p hp ih =>
    have hw := variation_window hk (show 2*k ≤ (p+1)*k by gcongr; omega) N
    have sub : variation k ((p+1)*k-k+1) (k-1+N) ≤ variation k (p*k) (k+N) := by
      rw [show (p+1)*k-k+1=p*k+1 by rw [Nat.add_mul]; simp]
      exact variation_subinterval k _ _ _ _ (by omega)
    have inc : ((k-1:ℕ):ℝ)*variation k ((p+1)*k-k+1) (k-1+N) ≤ (k:ℝ)*variation k (p*k) (k+N) :=
      mul_le_mul (by exact_mod_cast (Nat.sub_le k 1)) sub
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    have g := hw.trans (inc.trans (ih (k+N)))
    rw [Nat.factorial_succ,Nat.cast_mul]
    have pp : (0:ℝ)<(p+1:ℕ) := by positivity
    have fp : (0:ℝ)<p.factorial := by positivity
    apply (le_div_iff₀ (mul_pos pp fp)).2
    have z := (le_div_iff₀ fp).mp g
    push_cast at z ⊢
    nlinarith only [z]

theorem variation_factorial {k p : ℕ} (hk : 3≤k) (hp : 2≤p) :
    ∑' i : ℕ, (k:ℝ)*|cycleDelta k (p*k+i)| ≤ 1/(p.factorial:ℝ) := by
  apply Real.tsum_le_of_sum_range_le fun _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  intro N
  rw [←Finset.mul_sum]
  exact variation_factorial_finite hk p hp N


theorem cycleDelta_at {k : ℕ} (hk : 3≤k) : cycleDelta k k = 1/(k:ℝ) := by
  have zero : cycleProbability k (k-1)=0 := by
    simp [cycleProbability,realE,no_short_row (by omega : 0<k-1) (by omega : k-1<k)]
  rw [cycleDelta,zero,sub_zero,single_probability hk (le_refl k) (by omega)]

theorem variation_full_finite {k : ℕ} (hk : 3≤k) (N : ℕ) :
    (k:ℝ)*variation k k N ≤ 2 := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have sub := variation_subinterval k k 0 N (1+(k-1+N)) (by omega)
  simp only [add_zero] at sub
  rw [variation_add,variation_add,show k+1+(k-1)=2*k by omega] at sub
  have one : variation k k 1 = 1/(k:ℝ) := by simp [variation,cycleDelta_at hk]
  rw [one] at sub
  have a := mul_le_mul_of_nonneg_left sub kp.le
  have eq : (k:ℝ)*(1/k)=1 := by field_simp
  nlinarith only [a,variation_start_bound hk,variation_two hk N,eq]

/-- Absolute summability and uniform total variation of the actual unweighted
permutation probabilities. -/
theorem cycle_variation {k : ℕ} (hk : 3≤k) :
    Summable (fun i : ℕ => (k:ℝ)*|cycleDelta k (k+i)|) ∧
      ∑' i : ℕ, (k:ℝ)*|cycleDelta k (k+i)| ≤ 2 := by
  have pos (i : ℕ) : 0≤(k:ℝ)*|cycleDelta k (k+i)| :=
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have bound (N : ℕ) : ∑ i ∈ Finset.range N, (k:ℝ)*|cycleDelta k (k+i)| ≤ 2 := by
    rw [←Finset.mul_sum]; exact variation_full_finite hk N
  exact ⟨summable_of_sum_range_le pos bound,Real.tsum_le_of_sum_range_le pos bound⟩

end LongCycle
