import LongCycle.ConditionalOccupancy
import LongCycle.WindowIncrement

noncomputable section
namespace LongCycle.Series
open scoped BigOperators
open Filter

theorem conditional_exponential {k l u : ℕ} (hk : 2≤k) (hl : 3≤l) (hu : l≤u) (n : ℕ) :
    cycleProbability l u-occupancy n k u ≤ (u:ℝ)*Real.exp ((k:ℝ)-(n:ℝ)*l/(2*u)) := by
  have up : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have lu : (l:ℝ)≤u := by exact_mod_cast hu
  have base : 0≤1-(l:ℝ)/(2*u) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have h := Real.add_one_le_exp (-(l:ℝ)/(2*u))
  have ex : 1-(l:ℝ)/(2*u) ≤ Real.exp (-(l:ℝ)/(2*u)) := by rw [neg_div] at h ⊢; linarith
  have two := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
    (show (2:ℝ)≤Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) k
  calc
    _ ≤ _ := occupancy_conditional_deficit hk hl u n hu
    _ ≤ (u:ℝ)*(Real.exp 1)^k*(Real.exp (-(l:ℝ)/(2*u)))^n :=
      mul_le_mul (mul_le_mul_of_nonneg_left two up.le) (pow_le_pow_left₀ base ex n)
        (pow_nonneg base n) (by positivity)
    _ = _ := by rw [mul_assoc,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]; congr 2; ring

/-- Explicit lower bound at every moving color count up to twice √n. -/
theorem effective_conditional_occupancy {n : ℕ} (big : 1048576≤n) :
    ∀ k u : ℕ, 2≤k → 4*k≤n → 0<u → (u:ℝ)≤2*Real.sqrt n →
      99/100 ≤ (5+8*(u:ℝ)*k/n)*occupancy n k u := by
  let b : ℝ := 1/8
  let x := Real.sqrt (n:ℝ)
  have xp : 1024≤x := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by exact_mod_cast big)
  have x0 : 0<x := by linarith
  have xx : x^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have four := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1024) xp 4
  have six := mul_le_mul_of_nonneg_right four (sq_nonneg x)
  have expbd := Real.pow_div_factorial_le_exp (x:=x/8) (by positivity) 6
  norm_num [Nat.factorial] at expbd
  have lg : 800*(n:ℝ) < Real.exp (x/8) := by nlinarith only [six,expbd,xx,sq_pos_of_pos x0]
  have small : 8*(n:ℝ)*Real.exp (-b*Real.sqrt n)<1/100 := by
    rw [show -b*Real.sqrt n=-(x/8) by dsimp [b,x]; ring,Real.exp_neg,←div_eq_mul_inv,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith only [lg]
  intro k u hk hn hu uc
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have ratio : 4*(k:ℝ)≤n := by exact_mod_cast hn
  have qn := occupancy_nonnegative (n:=n) (k:=k) (u:=u) hk
  have nn : 0≤8*(u:ℝ)*k/n := by positivity
  by_cases short : u<3
  · have lo := (div_le_iff₀ up).mp (occupancy_lower (n:=n) hk (by omega) hu)
    have us : (u:ℝ) ≤ 2 := by exact_mod_cast (show u≤2 by omega)
    nlinarith only [lo,mul_le_mul_of_nonneg_right us qn,mul_nonneg nn qn,qn]
  let T := 4*(u:ℝ)*k/n
  let l := max 3 ⌈T⌉₊
  have Tp : 0≤T := by dsimp [T]; positivity
  have tl : T≤(l:ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (le_max_right 3 ⌈T⌉₊))
  have hl : 3≤l := le_max_left _ _
  have lu : l≤u := by
    apply max_le (by omega)
    apply Nat.ceil_le.mpr ((div_le_iff₀ np).mpr _)
    nlinarith only [mul_le_mul_of_nonneg_right ratio up.le]
  have lr : (l:ℝ)≤u := by exact_mod_cast lu
  have lp : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
  have lt : (l:ℝ)≤3+T := by
    dsimp [l]; rw [Nat.cast_max]
    exact max_le (by norm_num; linarith) ((Nat.ceil_lt_add_one Tp).le.trans (by linarith))
  let r := Real.sqrt (n:ℝ)
  have rp : 0<r := Real.sqrt_pos.mpr np
  have sq : r^2=(n:ℝ) := Real.sq_sqrt np.le
  have e1 : (k:ℝ)≤(n:ℝ)*l/(4*u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    change 4*(u:ℝ)*k/n≤l at tl
    have := (div_le_iff₀ np).mp tl
    linarith
  have e2 : r/8≤(n:ℝ)*l/(4*u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    change (u:ℝ)≤2*r at uc
    nlinarith only [mul_le_mul_of_nonneg_left uc rp.le,mul_le_mul_of_nonneg_left lp np.le,sq]
  have ex : (k:ℝ)-(n:ℝ)*l/(2*u) ≤ -b*r := by
    dsimp [b]
    linarith only [e1,e2,show (n:ℝ)*l/(2*u)=2*((n:ℝ)*l/(4*u)) by ring]
  have defect := (conditional_exponential hk hl lu n).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ex) up.le)
  let a := 2*(l:ℝ)-1
  have ap : 0<a := by dsimp [a]; linarith
  have prob := (probability_bounds hl lu).1
  change 1/a≤cycleProbability l u at prob
  have one := (div_le_iff₀ ap).mp prob
  have err : a*((u:ℝ)*Real.exp (-b*r)) ≤ 8*(n:ℝ)*Real.exp (-b*r) := by
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have zz := (sq_le_sq₀ up.le (mul_nonneg (by norm_num) rp.le)).mpr uc
    dsimp [a]
    nlinarith only [zz,sq,mul_le_mul_of_nonneg_right lr up.le,up]
  have ctl := mul_le_mul_of_nonneg_left defect ap.le
  have aq : 99/100 ≤ a*occupancy n k u := by
    change 8*(n:ℝ)*Real.exp (-b*r)<1/100 at small
    nlinarith only [one,ctl,err,small]
  have low : a≤5+8*(u:ℝ)*k/n := by
    dsimp [a]; dsimp [T] at lt
    rw [show 8*(u:ℝ)*k/n=2*(4*(u:ℝ)*k/n) by ring]
    linarith only [lt]
  exact aq.trans (mul_le_mul_of_nonneg_right low qn)

/-- A lower bound uniform in the three moving indices. -/
theorem moving_conditional_occupancy :
    ∀ᶠ n : ℕ in atTop, ∀ k u : ℕ, 2≤k → 4*k≤n → 0<u → (u:ℝ)≤2*Real.sqrt n →
      99/100 ≤ (5+8*(u:ℝ)*k/n)*occupancy n k u := by
  filter_upwards [eventually_ge_atTop 1048576] with n hn
  exact effective_conditional_occupancy hn

/-- The other grid estimate for the relative increment, well adapted to
degrees much larger than the cycle threshold. -/
theorem occupancy_increment_numerator {n k u : ℕ} (hk : 2≤k) (hn : 2*k-1≤n) (hu : 0<u) :
    occupancy n k u*relativeIncrement n k u ≤ (u:ℝ)/((n:ℝ)+1)+1/Real.sqrt (3*(k:ℝ)-2) := by
  let j := k-1
  have kn : k≤n := by omega
  have jpos : 0<j := by dsimp [j]; omega
  have jn : j<n := by dsimp [j]; omega
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have qp := (one_div_pos.mpr up).trans_le (occupancy_lower (n:=n) hk kn hu)
  have eq : occupancy n k u*relativeIncrement n k u = (u:ℝ)*(occupancy (n+1) k u-occupancy n k u) := by
    unfold relativeIncrement; field_simp
  let f (b : ℕ) := binMass n j ((b:ℝ)/u)*occupancy (n-j) k (u-b)
  have row := binomial_occupancy_update (n:=n) hk (by omega) hu
  rw [show n+1-k=n-j by dsimp [j]; omega] at row
  change _ = ∑ b ∈ Finset.range (u+1), f b at row
  have last : f u = 0 := by simp [f,binMass,div_self up.ne',zero_pow (show n-j≠0 by omega)]
  rw [Finset.sum_range_succ,last,add_zero] at row
  rw [eq,row]
  have term (b : ℕ) (hb : b<u) : f b ≤ binMass n j ((b:ℝ)/u) :=
    mul_le_of_le_one_right (binMass_nonneg ⟨by positivity,(div_le_one up).mpr (by exact_mod_cast hb.le)⟩ _ _)
      (occupancy_upper k hk (u-b) (n-j))
  have grid := (Finset.sum_le_sum (fun b hb => term b (Finset.mem_range.mp hb))).trans (binMass_grid jpos jn hu)
  have peak := binMass_mode_le_central (j:=j) (n:=n) jpos (by dsimp [j]; omega)
  have id : 3*(j:ℝ)+1 = 3*(k:ℝ)-2 := by dsimp [j]; rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
  rw [id] at peak
  exact grid.trans (add_le_add_left peak _)

end LongCycle.Series

