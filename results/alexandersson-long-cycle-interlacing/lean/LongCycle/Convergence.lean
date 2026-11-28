import LongCycle.PositiveSeries
import LongCycle.Reflection
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace LongCycle.Series
open PowerSeries
open scoped BigOperators PowerSeries

theorem expansion_hasSum {n k : ℕ} (hn : 0 < n) {t : ℝ} (ht : ‖t‖ < 1) :
    HasSum (fun u : ℕ => ((coeff u (normalized n k):ℤ):ℝ) * t^u)
      ((realE n k).eval t/(1-t)^n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let p := realE (m+1) k
  let f := fun i : ℕ => p.coeff i*t^i
  let g := fun j : ℕ => ((j+m).choose m:ℝ)*t^j
  have hzero (i : ℕ) (hi : i ∉ Finset.range (p.natDegree+1)) : f i = 0 := by
    simp only [Finset.mem_range,not_lt] at hi
    simp [f,Polynomial.coeff_eq_zero_of_natDegree_lt (p:=p) (by omega : p.natDegree < i)]
  have hf : HasSum f (p.eval t) := by
    rw [Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero hzero
  have hg : HasSum g (1/(1-t)^(m+1)) := hasSum_choose_mul_geometric_of_norm_lt_one m ht
  have hfn : Summable fun i => ‖f i‖ :=
    (hasSum_sum_of_ne_finset_zero (s:=Finset.range (p.natDegree+1)) (fun i hi => by simp [hzero i hi])).summable
  have hgn : Summable fun i => ‖g i‖ := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one m (r:=‖t‖) (by simpa using ht)).summable
    simpa [g,norm_mul,norm_pow] using h
  have h := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [hf.tsum_eq,hg.tsum_eq,mul_one_div] at h
  apply h.congr_fun
  intro u
  simp only [normalized,geometric,mk_one_pow_eq_mk_choose_add,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Polynomial.coeff_coe,coeff_mk]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hab : t^i*t^(u-i)=t^u := by rw [←pow_add,Nat.add_sub_of_le (Finset.mem_range.mp hi |> Nat.le_of_lt_succ)]
  dsimp [f,g,p,realE]
  simp only [Polynomial.coeff_map,Int.coe_castRingHom]
  rw [Nat.add_comm m (u-i),←hab]
  ring

/-- Every single cycle is admissible when k ≤ n. After normalization this
bounds each coefficient by the corresponding single-cycle coefficient. -/
theorem single_weight_le {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (u : ℕ) :
    (u:ℤ)^(n-1) ≤ coeff u (normalized n k) := by
  rw [←single_coeff n (by omega) u]
  have hcoef (j : ℕ) : (E n n).coeff j ≤ (E n k).coeff j := by
    simp only [coeff_E]
    apply Int.ofNat_le.mpr
    apply Finset.card_le_card
    intro σ h
    simp only [Finset.mem_filter] at h ⊢
    refine ⟨h.1,?_,h.2.2⟩
    exact fun x d hd => h.2.1 x ⟨d.val,lt_of_lt_of_le d.isLt hn⟩ hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [normalized,geometric,mk_one_pow_eq_mk_choose_add,coeff_mul,Polynomial.coeff_coe,coeff_mk]
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_right (hcoef x.1) (by positivity)

def occupancy (n k u : ℕ) : ℝ := ((coeff u (normalized n k):ℤ):ℝ)/(u:ℝ)^n

theorem occupancy_lower {n k u : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hu : 0<u) :
    1/(u:ℝ) ≤ occupancy n k u := by
  have hx : 0 < (u:ℝ) := by exact_mod_cast hu
  have h : (u:ℝ)^(n-1) ≤ ((coeff u (normalized n k):ℤ):ℝ) := by exact_mod_cast single_weight_le hk hn u
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply (div_le_div_iff₀ hx (pow_pos hx _)).2
  simp only [one_mul,pow_succ,Nat.succ_sub_one] at h ⊢
  exact mul_le_mul_of_nonneg_right h hx.le

end LongCycle.Series
