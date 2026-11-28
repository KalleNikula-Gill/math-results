import LongCycle.OccupancyRatio
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

theorem binMass_moment (n : ℕ) (x y z : ℝ) :
    ∑ j ∈ Finset.range (n+1), binMass n j x*y^j*z^(n-j) = (x*y+(1-x)*z)^n := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  simp only [binMass,mul_pow]
  ring

/-- A uniform bound on the probability that some cycle of colors is deficient.
The estimate is derived directly from the permutation-coefficient definition. -/
theorem occupancy_deficit_sharp {k : ℕ} (hk : 2≤k) (u n : ℕ) (hu : 0<u) :
    1-occupancy n k u ≤ (u:ℝ)*2^(k-1)*(1-1/(2*(u:ℝ)))^n := by
  induction u using Nat.strong_induction_on generalizing n with
  | h u ih =>
    set A := (2:ℝ)^(k-1) with hA
    let B := 1-1/(2*(u:ℝ))
    have up : (0:ℝ)<u := by exact_mod_cast hu
    have one : (1:ℝ)≤u := by exact_mod_cast hu
    have Apos : 0<A := by positivity
    have Ble : (1/2:ℝ)≤B := by
      dsimp [B]; have v : 1/(2*(u:ℝ)) ≤ 1/2 := by apply one_div_le_one_div_of_le (by norm_num); linarith
      linarith
    have Bpos : 0<B := by linarith
    have indicator (j : ℕ) (hj : j≤k-1) : 1≤A*(1/2:ℝ)^j := by
      rw [hA,one_div,inv_pow,←div_eq_mul_inv]
      exact (one_le_div₀ (by positivity)).2 (pow_le_pow_right₀ (by norm_num) hj)
    by_cases short : n<k
    · have p := occupancy_nonnegative (k:=k) (n:=n) (u:=u) hk
      have lb := (indicator n (by omega)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) Ble n) Apos.le)
      change 1-occupancy n k u ≤ u*A*B^n
      nlinarith only [p,lb,mul_le_mul_of_nonneg_right one (mul_nonneg Apos.le (pow_nonneg Bpos.le n))]
    let K := (Finset.range (n+1)).filter (k≤·)
    let f (b : ℕ) := ∑ j ∈ K, binMass n j ((b:ℝ)/u)*occupancy (n-j) k (u-b)
    have eqn := color_decomposition (n:=n) (k:=k) (u:=u) hk (by omega) hu
    change (u:ℝ)*occupancy n k u = ∑ b ∈ Finset.range (u+1), f b at eqn
    have fzero : f 0 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [binMass,zero_pow (by have := (Finset.mem_filter.mp hj).2; omega : j≠0)]
    have fu : f u = 1 := by
      have nK : n∈K := Finset.mem_filter.mpr ⟨by simp,by omega⟩
      dsimp only [f]
      rw [Finset.sum_eq_single_of_mem n nK]
      · simp [binMass,div_self up.ne',occupancy_zero_balls]
      · intro j hj hjn
        have lt : j<n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        simp [binMass,div_self up.ne',zero_pow (by omega : n-j≠0)]
    have per (b : ℕ) (bp : 0<b) (bu : b≤u) : 1-f b ≤ u*A*B^n := by
      rcases bu.eq_or_lt with rfl | small
      · rw [fu,sub_self]; positivity
      let v := u-b
      let x : ℝ := (b:ℝ)/u
      let z : ℝ := 1-1/(2*(v:ℝ))
      have vp : 0<v := by dsimp [v]; omega
      have vr : (0:ℝ)<v := by exact_mod_cast vp
      have vn : (v:ℝ)=(u:ℝ)-b := by dsimp [v]; rw [Nat.cast_sub small.le]
      have zpos : 0≤z := by
        have vv : (1:ℝ)≤v := by exact_mod_cast vp
        dsimp [z]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
      have hx : x ∈ Set.Icc 0 1 := ⟨div_nonneg (Nat.cast_nonneg _) up.le,(div_le_one up).mpr (by exact_mod_cast small.le)⟩
      have delta : x+(1-x)*z=B := by
        dsimp only [x,z,B]
        have nz : (u:ℝ)-b ≠ 0 := vn ▸ vr.ne'
        rw [vn]; field_simp [up.ne',nz]; ring
      have xB : x*(1/2)+(1-x)*1≤B := by
        have b1 : (1:ℝ) ≤ b := by exact_mod_cast bp
        have lower : 1/(u:ℝ) ≤ x := div_le_div_of_nonneg_right b1 up.le
        rw [show B = 1-1/(u:ℝ)/2 by dsimp [B]; ring]
        linarith
      have low : 0≤x*(1/2)+(1-x)*1 := add_nonneg (mul_nonneg hx.1 (by norm_num)) (by linarith [hx.2])
      have eqf : f b = ∑ j ∈ Finset.range (n+1), binMass n j x *
            (if k≤j then occupancy (n-j) k v else 0) := by
        dsimp only [f,K,x,v]
        simp only [Finset.sum_filter,mul_ite,mul_zero]
      have pointwise (j : ℕ) : 1-(if k≤j then occupancy (n-j) k v else 0)
          ≤ A*(1/2:ℝ)^j+v*A*z^(n-j) := by
        split_ifs with hj
        · have ind := ih v (by dsimp [v]; omega) (n-j) vp
          exact ind.trans (le_add_of_nonneg_left (mul_nonneg Apos.le (by positivity)))
        · simp only [sub_zero]
          exact (indicator j (by omega)).trans (le_add_of_nonneg_right (by positivity))
      calc
        1-f b = ∑ j ∈ Finset.range (n+1), binMass n j x*(1-(if k≤j then occupancy (n-j) k v else 0)) := by
          rw [eqf]; simp only [mul_sub,mul_one,Finset.sum_sub_distrib,binMass_total]
        _ ≤ ∑ j ∈ Finset.range (n+1), binMass n j x*(A*(1/2:ℝ)^j+v*A*z^(n-j)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pointwise j) (binMass_nonneg hx n j)
        _ = A*(x*(1/2)+(1-x)*1)^n+v*A*(x*1+(1-x)*z)^n := by
          rw [←binMass_moment,←binMass_moment,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          simp only [one_pow,mul_one]; ring
        _ ≤ A*B^n+v*A*B^n := by
          rw [show x*1+(1-x)*z = B by simpa using delta]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low xB n) Apos.le) _
        _ ≤ u*A*B^n := by
          have vu : 1+(v:ℝ)≤u := by
            rw [vn]
            have : (1:ℝ)≤b := by exact_mod_cast bp
            linarith
          nlinarith only [mul_le_mul_of_nonneg_right vu (mul_nonneg Apos.le (pow_nonneg Bpos.le n))]
    rw [Finset.sum_range_succ',fzero,add_zero] at eqn
    have summed := Finset.sum_le_sum (s:=Finset.range u) fun i hi => per (i+1) (Nat.succ_pos _) (Finset.mem_range.mp hi)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,←eqn] at summed
    apply le_of_mul_le_mul_left (a:=(u:ℝ)) _ up
    change (u:ℝ)*(1-occupancy n k u)≤u*(u*A*B^n)
    linarith only [summed]

theorem occupancy_deficit_bound {k : ℕ} (hk : 2≤k) (u n : ℕ) (hu : 0<u) :
    1-occupancy n k u ≤ (u:ℝ)*2^k*(1-1/(2*(u:ℝ)))^n := by
  have up : (1:ℝ)≤u := by exact_mod_cast hu
  have b : 0 ≤ 1-1/(2*(u:ℝ)) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  exact (occupancy_deficit_sharp hk u n hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le _ _))
      (Nat.cast_nonneg _)) (pow_nonneg b n))

theorem occupancy_deficit_exponential {k u : ℕ} (hk : 2≤k) (hu : 0<u) (n : ℕ) :
    1-occupancy n k u ≤ (u:ℝ)*Real.exp ((k:ℝ)-(n:ℝ)/(2*u)) := by
  have up : (1:ℝ)≤u := by exact_mod_cast hu
  have hp : (0:ℝ)<2*u := by linarith
  have base : 0 ≤ 1-1/(2*(u:ℝ)) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have ex := Real.add_one_le_exp (-(1/(2*(u:ℝ))))
  have w := pow_le_pow_left₀ base (show 1-1/(2*(u:ℝ)) ≤ Real.exp (-(1/(2*(u:ℝ)))) by linarith) n
  have two := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show (2:ℝ)≤Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) k
  calc
    _ ≤ (u:ℝ)*2^k*(1-1/(2*(u:ℝ)))^n := occupancy_deficit_bound hk u n hu
    _ ≤ (u:ℝ)*(Real.exp 1)^k*(Real.exp (-(1/(2*(u:ℝ)))))^n :=
      mul_le_mul (mul_le_mul_of_nonneg_left two (Nat.cast_nonneg _)) w (pow_nonneg base n) (by positivity)
    _ = _ := by rw [mul_assoc,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]; congr 2; ring

/-- The occupancy defect and the consecutive-degree increment both vanish
uniformly in color counts up to C√n and thresholds up to √n/(4C). -/
theorem moving_occupancy_control (C ε : ℝ) (hc : 0<C) (he : 0<ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ k u : ℕ, 2≤k → k≤n → 0<u →
      (u:ℝ) ≤ C*Real.sqrt n → (k:ℝ) ≤ Real.sqrt n/(4*C) →
      1-occupancy n k u < ε ∧ relativeIncrement n k u < ε := by
  let b := 1/(4*C)
  have bp : 0<b := by dsimp [b]; positivity
  let bound (n : ℕ) := C^2*(n:ℝ)*Real.exp (-b*Real.sqrt n)
  have tends : Filter.Tendsto bound Filter.atTop (nhds 0) := by
    have sr : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop := by
      simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b bp).comp sr
    have scaled := lim.const_mul (C^2)
    convert scaled using 1
    · ext n
      dsimp [bound,Function.comp_def]
      rw [Real.rpow_two,Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    · simp
  filter_upwards [tends.eventually_lt_const (show 0<min (1/2) (ε/2) by positivity)] with n small k u hk hkn hu uc kc
  let r := Real.sqrt n
  have rp : 0<r := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
  have r2 : r^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have up1 : (1:ℝ)≤u := by exact_mod_cast hu
  have divbound : r/(2*C) ≤ (n:ℝ)/(2*u) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    change (u:ℝ) ≤ C*r at uc
    nlinarith only [mul_le_mul_of_nonneg_left uc rp.le,congrArg (fun x:ℝ => x*C) r2]
  have ex : (k:ℝ)-(n:ℝ)/(2*u) ≤ -b*r := by
    change (k:ℝ)≤ r/(4*C) at kc
    dsimp [b]; linarith only [kc,divbound,show r/(2*C)=2*(r/(4*C)) by ring,show 1/(4*C)*r=r/(4*C) by ring]
  have err := occupancy_deficit_exponential hk hu n
  have defect : (u:ℝ)*(1-occupancy n k u) ≤ bound n := by
    calc
      _ ≤ (u:ℝ)*(u*Real.exp ((k:ℝ)-(n:ℝ)/(2*u))) := mul_le_mul_of_nonneg_left err up.le
      _ = (u:ℝ)^2 * Real.exp ((k:ℝ)-(n:ℝ)/(2*u)) := by ring
      _ ≤ (C*r)^2*Real.exp (-b*r) :=
        mul_le_mul ((sq_le_sq₀ up.le (mul_pos hc rp).le).mpr uc) (Real.exp_le_exp.mpr ex)
          (Real.exp_pos _).le (sq_nonneg _)
      _ = bound n := by dsimp [bound]; rw [mul_pow,r2]
  have qle := occupancy_upper k hk u n
  have smallDef : 1-occupancy n k u < min (1/2) (ε/2) :=
    (le_mul_of_one_le_left (sub_nonneg.mpr qle) up1).trans_lt (defect.trans_lt small)
  have qpos : 1/2 < occupancy n k u := by linarith only [smallDef.trans_le (min_le_left _ _)]
  have increment : (u:ℝ)*(occupancy (n+1) k u-occupancy n k u) < ε/2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (occupancy_upper k hk u (n+1)) _) up.le).trans_lt
      ((defect.trans_lt small).trans_le (min_le_right _ _))
  refine ⟨by linarith only [smallDef.trans_le (min_le_right _ _),he],?_⟩
  apply (div_lt_iff₀ (by linarith : 0<occupancy n k u)).mpr
  nlinarith only [increment,mul_lt_mul_of_pos_left qpos he]

end LongCycle.Series

