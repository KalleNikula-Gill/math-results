import LongCycle.BinomialTail

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

theorem binMass_remove (n j : ℕ) (hj : j≤n+1) (x : ℝ) :
    ((n+1-j:ℕ):ℝ)*binMass (n+1) j x = ((n:ℝ)+1)*(1-x)*binMass n j x := by
  by_cases h : j=n+1
  · subst j; simp [binMass]
  have hp : n+1-j=n-j+1 := by omega
  have hc : ((n+1-j:ℕ):ℝ)*((n+1).choose j:ℝ) = ((n:ℝ)+1)*(n.choose j:ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.choose_mul_succ_eq n j).symm :
      (n+1-j)*(n+1).choose j=(n+1)*n.choose j)
  unfold binMass
  rw [hp,pow_succ] at *
  linear_combination x^j*(1-x)^(n-j)*(1-x)*hc

/-- The second upper bound on occupancy in the outer-sign argument. -/
theorem occupancy_upper_ratio (k : ℕ) (hk : 2≤k) (u : ℕ) (hu : 0<u) (n : ℕ) :
    occupancy n k u ≤ (n:ℝ)/((k:ℝ)*u) := by
  induction u using Nat.strong_induction_on generalizing n with
  | h u ih =>
    have up : (0:ℝ)<u := by exact_mod_cast hu
    have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    by_cases z : n=0
    · subst n; simp [occupancy_zero_balls,hu.ne']
    by_cases ht : n<k
    · rw [show occupancy n k u = 0 by simp [occupancy,normalized,no_short_row (by omega : 0<n) ht]]
      positivity
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
    let I := (Finset.range (m+2)).filter (k≤·)
    let f (b : ℕ) := ∑ j ∈ I, binMass (m+1) j ((b:ℝ)/u)*occupancy (m+1-j) k (u-b)
    have h := color_decomposition (n:=m+1) (u:=u) hk (by omega) hu
    change (u:ℝ)*occupancy (m+1) k u = ∑ b ∈ Finset.range (u+1), f b at h
    have last : f u = 1 := by
      have hm : m+1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
      unfold f
      rw [Finset.sum_eq_single (m+1)]
      · simp [binMass,div_self up.ne',occupancy_zero_balls]
      · intro j hj hjn
        have bnd := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        simp [binMass,div_self up.ne',zero_pow (by omega : m+1-j ≠ 0)]
      · exact fun hy => False.elim (hy hm)
    let c := ((m:ℝ)+1)/((k:ℝ)*u)
    have cp : 0≤c := by dsimp [c]; positivity
    have bound (b : ℕ) (hb : b<u) :
        f b ≤ c*(binTail m k).eval ((b:ℝ)/u) := by
      have hx : (b:ℝ)/u∈Set.Icc 0 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) up.le,(div_le_one up).mpr (by exact_mod_cast hb.le)⟩
      have her : ∑ j ∈ I, binMass m j ((b:ℝ)/u) = (binTail m k).eval ((b:ℝ)/u) := by
        rw [binTail_eval]
        simp only [I,Finset.sum_filter]
        rw [Finset.sum_range_succ]
        simp [binMass]
      rw [←her,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ m+1 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hjk := (Finset.mem_filter.mp hj).2
      by_cases bz : b=0
      · subst b; simp [binMass,zero_pow (by omega : j≠0)]
      have dpos : (0:ℝ)<((u-b:ℕ):ℝ) := by exact_mod_cast (show 0<u-b by omega)
      have irec := ih (u-b) (by omega) (by omega) (m+1-j)
      calc
        _ ≤ binMass (m+1) j ((b:ℝ)/u)*(((m+1-j:ℕ):ℝ)/((k:ℝ)*((u-b:ℕ):ℝ))) :=
          mul_le_mul_of_nonneg_left irec (binMass_nonneg hx _ _)
        _ = _ := by
          have hh := binMass_remove m j hjn ((b:ℝ)/u)
          have dd : 1-(b:ℝ)/u=((u-b:ℕ):ℝ)/u := by rw [Nat.cast_sub hb.le]; field_simp
          rw [dd] at hh
          dsimp [c]
          field_simp [kp.ne',up.ne',dpos.ne'] at hh ⊢
          linear_combination hh
    have grid : ∑ b ∈ Finset.range u, (binTail m k).eval ((b:ℝ)/u) ≤
        (u:ℝ)*((m+1-k:ℕ):ℝ)/((m:ℝ)+1) := by
      by_cases ok : k≤m
      · exact binTail_grid _ _ _ (by omega) ok hu
      · simp [binTail,show m+1-k=0 by omega]
    have sumle : ∑ b ∈ Finset.range u, f b ≤ c*((u:ℝ)*((m+1-k:ℕ):ℝ)/((m:ℝ)+1)) := by
      calc
        _ ≤ ∑ b ∈ Finset.range u, c*(binTail m k).eval ((b:ℝ)/u) :=
          Finset.sum_le_sum fun b hb => bound b (Finset.mem_range.mp hb)
        _ = _ := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left grid cp
    rw [Finset.sum_range_succ,last] at h
    apply (le_div_iff₀ (mul_pos kp up)).2
    have hfin : (occupancy (m+1) k u)*(k*u) ≤
        (c*((u:ℝ)*((m+1-k:ℕ):ℝ)/((m:ℝ)+1))+1)*k := by
      have w := mul_le_mul_of_nonneg_right (add_le_add_right sumle 1) kp.le
      rw [←h] at w
      linarith only [w]
    convert hfin using 1
    dsimp [c]
    rw [Nat.cast_sub (by omega : k≤m+1),Nat.cast_succ]
    field_simp [kp.ne',up.ne']
    ring

theorem occupancy_bounds {k n u : ℕ} (hk : 2≤k) (hn : k≤n) (hu : 0<u) :
    1/(u:ℝ) ≤ occupancy n k u ∧ occupancy n k u ≤ min 1 ((n:ℝ)/((k:ℝ)*u)) :=
  ⟨occupancy_lower hk hn hu,le_min (occupancy_upper k hk u n) (occupancy_upper_ratio k hk u hu n)⟩

end LongCycle.Series
