import LongCycle.OccupancyDeficit
import LongCycle.CycleProbability

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

private theorem a_short {l u : ℕ} (hu : 0<u) (hs : u<l) : cycleProbability l u=0 := by
  simp [cycleProbability,realE,no_short_row hu hs]

private theorem a_le_one {l : ℕ} (hl : 3≤l) (u : ℕ) : cycleProbability l u ≤ 1 := by
  by_cases z : u=0
  · subst u; simp [cycleProbability,realE,empty_row]
  by_cases short : u<l
  · rw [a_short (by omega) short]; norm_num
  have lp : (1:ℝ) ≤ l := by exact_mod_cast (show 1≤l by omega)
  exact (probability_bounds hl (by omega : l≤u)).2.trans ((div_le_one (by linarith)).mpr lp)

/-- The pointing recurrence for permutations with minimum cycle length l. -/
theorem cycleProbability_pointed {l : ℕ} (hl : 3≤l) (u : ℕ) :
    (u:ℝ)*cycleProbability l u =
      ∑ i ∈ Finset.range u, if l ≤ i+1 then cycleProbability l (u-(i+1)) else 0 := by
  have cum (m : ℕ) : (m:ℝ)*cycleProbability l m = ∑ i ∈ Finset.range (m+1-l), cycleProbability l i := by
    induction m with
    | zero => simp [Nat.sub_eq_zero_of_le (by omega : 1≤l)]
    | succ m ih =>
      by_cases long : l≤m+1
      · rw [Nat.cast_succ,probability_recurrence _ _ hl long,ih,show m+1+1-l=(m+1-l)+1 by omega,Finset.sum_range_succ]
      · simp [a_short (by omega : 0<m+1) (by omega : m+1<l),Nat.sub_eq_zero_of_le (by omega : m+1+1≤l)]
  rw [cum]
  let f (i : ℕ) := if i<u+1-l then cycleProbability l i else 0
  have id : ∑ i ∈ Finset.range (u+1-l), cycleProbability l i = ∑ i ∈ Finset.range u, f i := by
    dsimp only [f]
    rw [←Finset.sum_filter]
    congr 1
    ext i
    simp; omega
  rw [id,←Finset.sum_range_reflect f u]
  apply Finset.sum_congr rfl
  intro i hi
  have iu := Finset.mem_range.mp hi
  dsimp [f]
  simp only [show u-1-i=u-(i+1) by omega,show u-(i+1)<u+1-l ↔ l ≤ i+1 by omega]

private theorem conditional_moment (n : ℕ) (x y z : ℝ) :
    ∑ j ∈ Finset.range (n+1), binMass n j x*y^j*z^(n-j) = (x*y+(1-x)*z)^n := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  simp only [binMass,mul_pow]
  ring

/-- A second minimum length l is imposed on the color cycles in the lower
bound. The loss from deficient cycles is uniform over all the retained
lengths b≥l; no conditional independence is used. -/
theorem occupancy_conditional_deficit {k l : ℕ} (hk : 2≤k) (hl : 3≤l)
    (u n : ℕ) (hu : l≤u) :
    cycleProbability l u-occupancy n k u ≤ (u:ℝ)*2^k*(1-(l:ℝ)/(2*u))^n := by
  induction u using Nat.strong_induction_on generalizing n with
  | h u ih =>
    let A := (2:ℝ)^k
    let B := 1-(l:ℝ)/(2*u)
    have up : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
    have one : (1:ℝ)≤u := by exact_mod_cast (show 1≤u by omega)
    have lu : (l:ℝ)≤u := by exact_mod_cast hu
    have Ap : 0<A := by positivity
    have Bl : (1/2:ℝ) ≤ B := by
      dsimp [B]
      have h : (l:ℝ)/(2*u) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have Bp : 0<B := by linarith
    have ind (j : ℕ) (hj : j≤k) : 1≤A*(1/2:ℝ)^j := by
      dsimp [A]; rw [one_div,inv_pow,←div_eq_mul_inv]
      exact (one_le_div₀ (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hj)
    by_cases short : n<k
    · have lb := (ind n short.le).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) Bl n) Ap.le)
      change cycleProbability l u-occupancy n k u ≤ u*A*B^n
      nlinarith only [lb,a_le_one hl u,occupancy_nonnegative (n:=n) (u:=u) hk,
        mul_le_mul_of_nonneg_right one (mul_nonneg Ap.le (pow_nonneg Bp.le n))]
    let K := (Finset.range (n+1)).filter (k≤·)
    let f (b : ℕ) := ∑ j ∈ K, binMass n j ((b:ℝ)/u)*occupancy (n-j) k (u-b)
    have fn (b : ℕ) (bu : b≤u) : 0≤f b := by
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (binMass_nonneg ⟨by positivity,(div_le_one up).mpr (by exact_mod_cast bu)⟩ _ _) (occupancy_nonnegative hk)
    have eqn := color_decomposition (n:=n) (k:=k) (u:=u) hk (by omega) (by omega)
    change (u:ℝ)*occupancy n k u = ∑ b ∈ Finset.range (u+1), f b at eqn
    have fzero : f 0=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [binMass,zero_pow (by have := (Finset.mem_filter.mp hj).2; omega : j≠0)]
    have fu : f u=1 := by
      have nK : n∈K := Finset.mem_filter.mpr ⟨by simp,by omega⟩
      dsimp only [f]
      rw [Finset.sum_eq_single_of_mem n nK]
      · simp [binMass,div_self up.ne',occupancy_zero_balls]
      · intro j hj hjn
        have lt : j<n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        simp [binMass,div_self up.ne',zero_pow (by omega : n-j≠0)]
    have per (b : ℕ) (bu : b≤u) :
        (if l≤b then cycleProbability l (u-b) else 0)-f b ≤ u*A*B^n := by
      by_cases long : l≤b
      swap
      · rw [if_neg long]; exact (sub_nonpos.mpr (fn b bu)).trans (by positivity)
      rw [if_pos long]
      rcases bu.eq_or_lt with rfl | small
      · simp [fu,cycleProbability,realE,empty_row]; positivity
      let v := u-b
      have vp : 0<v := by dsimp [v]; omega
      by_cases vs : v<l
      · rw [show u-b=v by rfl,a_short vp vs]
        exact (sub_nonpos.mpr (fn b small.le)).trans (by positivity)
      have lv : l≤v := by omega
      let x : ℝ := (b:ℝ)/u
      let z : ℝ := 1-(l:ℝ)/(2*v)
      have vr : (0:ℝ)<v := by exact_mod_cast vp
      have vn : (v:ℝ)=(u:ℝ)-b := by dsimp [v]; rw [Nat.cast_sub small.le]
      have zpos : 0≤z := by
        dsimp [z]
        apply sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_)
        have : (l:ℝ)≤v := by exact_mod_cast lv
        linarith
      have hx : x ∈ Set.Icc 0 1 := ⟨div_nonneg (Nat.cast_nonneg _) up.le,(div_le_one up).mpr (by exact_mod_cast small.le)⟩
      have delta : x+(1-x)*z = B := by
        dsimp only [x,z,B]
        have nz : (u:ℝ)-b ≠ 0 := vn ▸ vr.ne'
        rw [vn]; field_simp [up.ne',nz]; ring
      have xB : x*(1/2)+(1-x)*1≤B := by
        have lb : (l:ℝ)≤b := by exact_mod_cast long
        have lower : (l:ℝ)/u ≤ x := div_le_div_of_nonneg_right lb up.le
        rw [show B=1-((l:ℝ)/u)/2 by dsimp [B]; ring]
        linarith only [lower]
      have low : 0≤x*(1/2)+(1-x)*1 := add_nonneg (mul_nonneg hx.1 (by norm_num)) (by linarith [hx.2])
      have eqf : f b = ∑ j ∈ Finset.range (n+1), binMass n j x *
          (if k≤j then occupancy (n-j) k v else 0) := by
        dsimp only [f,K,x,v]
        simp only [Finset.sum_filter,mul_ite,mul_zero]
      have point (j : ℕ) : cycleProbability l v-(if k≤j then occupancy (n-j) k v else 0) ≤
          A*(1/2:ℝ)^j+v*A*z^(n-j) := by
        split_ifs with hj
        · have old := ih v (by dsimp [v]; omega) (n-j) lv
          exact old.trans (le_add_of_nonneg_left (mul_nonneg Ap.le (by positivity)))
        · simp only [sub_zero]
          exact ((a_le_one hl v).trans (ind j (by omega))).trans (le_add_of_nonneg_right (by positivity))
      calc
        _ = ∑ j ∈ Finset.range (n+1), binMass n j x*(cycleProbability l v-(if k≤j then occupancy (n-j) k v else 0)) := by
          rw [eqf]; simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,binMass_total,one_mul,v]
        _ ≤ ∑ j ∈ Finset.range (n+1), binMass n j x*(A*(1/2:ℝ)^j+v*A*z^(n-j)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (point j) (binMass_nonneg hx n j)
        _ = A*(x*(1/2)+(1-x)*1)^n+v*A*(x*1+(1-x)*z)^n := by
          rw [←conditional_moment,←conditional_moment,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          simp only [one_pow,mul_one]; ring
        _ ≤ A*B^n+v*A*B^n := by
          rw [show x*1+(1-x)*z=B by simpa using delta]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low xB n) Ap.le) _
        _ ≤ u*A*B^n := by
          have vu : 1+(v:ℝ)≤u := by
            rw [vn]; have bp : (1:ℝ)≤b := by exact_mod_cast (show 1≤b by omega)
            linarith
          nlinarith only [mul_le_mul_of_nonneg_right vu (mul_nonneg Ap.le (pow_nonneg Bp.le n))]
    rw [Finset.sum_range_succ',fzero,add_zero] at eqn
    have summed := Finset.sum_le_sum (s:=Finset.range u) fun i hi => per (i+1) (Finset.mem_range.mp hi)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←eqn,
      ←cycleProbability_pointed hl u] at summed
    apply le_of_mul_le_mul_left (a:=(u:ℝ)) _ up
    change (u:ℝ)*(cycleProbability l u-occupancy n k u) ≤ u*(u*A*B^n)
    linarith only [summed]

end LongCycle.Series
