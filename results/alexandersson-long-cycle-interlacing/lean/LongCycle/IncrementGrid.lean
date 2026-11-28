import LongCycle.GeneralMassGrid

noncomputable section
namespace LongCycle.Series

/-- Removing a ball from the binomial weight cancels the complementary
color denominator in the occupancy upper bound. -/
theorem increment_grid {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (hu : 0<u) :
    relativeIncrement (n+1) k u ≤
      (u:ℝ)/k + (((n:ℝ)+1)/k)*binMass n (k-1) (((k-1:ℕ):ℝ)/n) := by
  let j := k-1
  have hj : 0<j := by dsimp [j]; omega
  have jn : j<n := by dsimp [j]; omega
  have nn : k≤n+1 := by omega
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have qlo := occupancy_lower (n:=n+1) hk nn hu
  have qp := (one_div_pos.mpr up).trans_le qlo
  let f (b : ℕ) := binMass (n+1) j ((b:ℝ)/u) * occupancy (n+1-j) k (u-b)
  have row := binomial_occupancy_update (n:=n+1) hk (by omega) hu
  rw [show n+1+1-k=n+1-j by dsimp [j]; omega] at row
  change _ = ∑ b ∈ Finset.range (u+1), f b at row
  have last : f u=0 := by
    simp [f,binMass,div_self up.ne',zero_pow (show n+1-j≠0 by omega)]
  rw [Finset.sum_range_succ,last,add_zero] at row
  have term (b : ℕ) (hb : b<u) :
      (u:ℝ)*f b ≤ (((n:ℝ)+1)/k)*binMass n j ((b:ℝ)/u) := by
    have rb : 0<u-b := by omega
    have sR : (0:ℝ) < ((u-b:ℕ):ℝ) := by exact_mod_cast rb
    have unit : (b:ℝ)/u ∈ Set.Icc 0 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) up.le,(div_le_one up).mpr (by exact_mod_cast hb.le)⟩
    have unr := occupancy_upper_ratio k hk (u-b) rb (n+1-j)
    have upper := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left unr (binMass_nonneg unit (n+1) j)) up.le
    apply upper.trans_eq
    have adj := binMass_remove n j (by omega) ((b:ℝ)/u)
    have sub : 1-(b:ℝ)/u=((u-b:ℕ):ℝ)/u := by rw [Nat.cast_sub hb.le]; field_simp
    calc
      _ = (((n+1-j:ℕ):ℝ)*binMass (n+1) j ((b:ℝ)/u))*((u:ℝ)/((k:ℝ)*(u-b:ℕ))) := by ring
      _ = (((n:ℝ)+1)/k)*binMass n j ((b:ℝ)/u) := by rw [adj,sub]; field_simp
  have summed := Finset.sum_le_sum (fun b hb => term b (Finset.mem_range.mp hb))
  rw [←Finset.mul_sum,←Finset.mul_sum,←row] at summed
  have d := binMass_grid hj jn hu
  have sr := (summed.trans (mul_le_mul_of_nonneg_left d (by positivity)))
  have rr : (((n:ℝ)+1)/k)*((u:ℝ)/((n:ℝ)+1)+binMass n j ((j:ℝ)/n)) =
      (u:ℝ)/k+(((n:ℝ)+1)/k)*binMass n j ((j:ℝ)/n) := by field_simp
  rw [rr] at sr
  let V := (u:ℝ)/k+(((n:ℝ)+1)/k)*binMass n j ((j:ℝ)/n)
  have Vn : 0≤V := add_nonneg (by positivity) (mul_nonneg (by positivity)
    (binMass_nonneg ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
       (div_le_one (show (0:ℝ)<n by exact_mod_cast (hj.trans jn))).mpr (by exact_mod_cast jn.le)⟩ _ _))
  have h := mul_le_mul_of_nonneg_left qlo Vn
  apply (div_le_iff₀ qp).mpr
  change _ ≤ V*occupancy (n+1) k u
  calc
    _ ≤ V/(u:ℝ) := (le_div_iff₀ up).mpr (by simpa only [mul_comm (u:ℝ)] using sr)
    _ = V*(1/u) := by ring
    _ ≤ _ := h

end LongCycle.Series
