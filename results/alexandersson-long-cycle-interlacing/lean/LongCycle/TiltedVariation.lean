import LongCycle.CycleVariation
import Mathlib.Analysis.Complex.Exponential

noncomputable section
namespace LongCycle
open scoped BigOperators

/-- The exponentially tilted mass includes the factor k. -/
def tiltedCycleMass (k v : ℕ) : ℝ :=
  (k:ℝ)*|cycleDelta k v| * Real.exp ((v:ℝ)/(2*k))

private theorem exp_half_le : Real.exp (1/2) ≤ 5/3 := by
  have h := Real.exp_bound' (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)≤1 by norm_num) (show 0<3 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem exp_window {k v r : ℕ} (hk : 0<k) (hv : v≤r*k) :
    Real.exp ((v:ℝ)/(2*k)) ≤ (5/3:ℝ)^r := by
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le r)
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ (by positivity)).2
  have h : (v:ℝ)≤(r:ℝ)*k := by exact_mod_cast hv
  linarith

private theorem tilt_segment (k t N r : ℕ) (hk : 0<k) (hu : ∀ i, i<N → t+i≤r*k) :
    (∑ i ∈ Finset.range N, tiltedCycleMass k (t+i)) ≤
    ((k:ℝ)*variation k t N)*(5/3:ℝ)^r := by
  simp only [variation,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (exp_window hk (hu i (Finset.mem_range.mp hi)))
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

private theorem first_tilt_block {k : ℕ} (hk : 3≤k) :
    (∑ i ∈ Finset.range k, tiltedCycleMass k (k+i)) ≤ 5/3+(5/3:ℝ)^2/2 := by
  conv_lhs => arg 1; rw [show k=(k-1)+1 by omega]
  rw [Finset.sum_range_succ',Nat.add_zero]
  have ub := tilt_segment k (k+1) (k-1) 2 (by omega) (by intro i hi; omega)
  have init := variation_start_bound hk
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have a : tiltedCycleMass k k ≤ 5/3 := by
    rw [tiltedCycleMass,cycleDelta_at hk,abs_of_pos (one_div_pos.mpr kp)]
    have z : (k:ℝ)*(1/k)=1 := by field_simp
    rw [z,one_mul,show (k:ℝ)/(2*k)=1/2 by field_simp]
    exact exp_half_le
  have shift : (∑ i ∈ Finset.range (k-1), tiltedCycleMass k (k+(i+1))) = ∑ i ∈ Finset.range (k-1), tiltedCycleMass k (k+1+i) := by
    apply Finset.sum_congr rfl; intro i _; rw [show k+(i+1)=k+1+i by omega]
  rw [shift]
  linarith only [ub,init,a]

private def tiltMajorant (p : ℕ) : ℝ := (5/3:ℝ)^(p+1)/(p.factorial:ℝ)

private theorem later_tilt_block {k p : ℕ} (hk : 3≤k) (hp : 2≤p) :
    (∑ i ∈ Finset.range k, tiltedCycleMass k (p*k+i)) ≤ tiltMajorant p := by
  have h := tilt_segment k (p*k) k (p+1) (by omega) (by intro i hi; rw [Nat.add_mul]; omega)
  have v := variation_factorial_finite hk p hp k
  calc
    _ ≤ _ := h
    _ ≤ (1/(p.factorial:ℝ))*(5/3:ℝ)^(p+1) := mul_le_mul_of_nonneg_right v (by positivity)
    _ = _ := by unfold tiltMajorant; ring

private theorem tiltMajorant_step (j : ℕ) :
    tiltMajorant (4+(j+1)) ≤ tiltMajorant (4+j)*(1/3) := by
  let p := 4+j
  change tiltMajorant (p+1) ≤ tiltMajorant p*(1/3)
  have eq : tiltMajorant (p+1)=tiltMajorant p*((5/3)/((p:ℝ)+1)) := by
    simp only [tiltMajorant,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    field_simp
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [tiltMajorant]; positivity)
  apply (div_le_iff₀ (by positivity)).2
  dsimp [p]
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) j]

private theorem tiltMajorant_tail (N : ℕ) :
    (∑ j ∈ Finset.range N, tiltMajorant (4+j)) ≤ tiltMajorant 4*(3/2) := by
  have point (j : ℕ) : tiltMajorant (4+j) ≤ tiltMajorant 4*(1/3:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply (tiltMajorant_step j).trans
      rw [pow_succ,←mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (by norm_num)
  have bsum := Finset.sum_le_sum (fun j (_ : j∈Finset.range N) => point j)
  rw [←Finset.mul_sum] at bsum
  refine bsum.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [tiltMajorant]; positivity))
  have h := geom_sum_mul (1/3:ℝ) N
  have h' := pow_nonneg (show 0≤(1/3:ℝ) by norm_num) N
  linarith

private theorem tilt_later_blocks {k : ℕ} (hk : 3≤k) (P : ℕ) :
    (∑ i ∈ Finset.range (P*k), tiltedCycleMass k (2*k+i)) ≤
    ∑ p ∈ Finset.range P, tiltMajorant (2+p) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ]
    apply add_le_add ih
    have e (i : ℕ) : 2*k+(P*k+i)=(2+P)*k+i := by ring
    simp only [e]
    exact later_tilt_block hk (by omega)

theorem tilted_cycle_partial {k : ℕ} (hk : 3≤k) (N : ℕ) :
    (∑ i ∈ Finset.range N, tiltedCycleMass k (k+i)) ≤ 1493/200 := by
  have hn : N≤k+((2+N)*k) := by
    have := Nat.le_mul_of_pos_right (2+N) (by omega : 0<k)
    omega
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun i _ _ => by dsimp [tiltedCycleMass]; positivity))
  rw [Finset.sum_range_add]
  simp_rw [show ∀ i:ℕ,k+(k+i)=2*k+i by intro i; omega]
  have b := (first_tilt_block hk)
  have l := tilt_later_blocks hk (2+N)
  rw [Finset.sum_range_add] at l
  have tail := tiltMajorant_tail N
  simp only [show ∀ i:ℕ,2+(2+i)=4+i by intro i; omega] at l
  norm_num [Finset.sum_range_succ,tiltMajorant,Nat.factorial] at b l tail ⊢
  linarith only [b,l,tail]

/-- The exponential moment at eta=1/2 is strictly below 15/2, uniformly
for every cycle length cutoff k≥3. There is no native computation. -/
theorem cycle_delta_tilt_half {k : ℕ} (hk : 3≤k) :
    Summable (fun i : ℕ => tiltedCycleMass k (k+i)) ∧
    ∑' i : ℕ, tiltedCycleMass k (k+i) < 15/2 := by
  have pos (i : ℕ) : 0≤tiltedCycleMass k (k+i) := by dsimp [tiltedCycleMass]; positivity
  exact ⟨summable_of_sum_range_le pos (tilted_cycle_partial hk),
    (Real.tsum_le_of_sum_range_le pos (tilted_cycle_partial hk)).trans_lt (by norm_num)⟩


/-- Direct form for cutoffs over the full unshifted range, without the factor k. -/
theorem cycle_delta_tilt_cutoff {k : ℕ} (hk : 3≤k) (N : ℕ) :
    (∑ v ∈ Finset.range (N+1), if k≤v then |cycleDelta k v| * Real.exp ((v:ℝ)/(2*k)) else 0) ≤
    (15/2)/(k:ℝ) := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  rw [←Finset.sum_filter]
  have filt : (Finset.range (N+1)).filter (k≤·) = Finset.Ico k (N+1) := by ext i; simp [and_comm]
  rw [filt,Finset.sum_Ico_eq_sum_range]
  apply (le_div_iff₀ kp).2
  rw [mul_comm,Finset.mul_sum]
  have h := tilted_cycle_partial hk (N+1-k)
  unfold tiltedCycleMass at h
  simp only [mul_assoc] at h
  exact h.trans (by norm_num)

end LongCycle

