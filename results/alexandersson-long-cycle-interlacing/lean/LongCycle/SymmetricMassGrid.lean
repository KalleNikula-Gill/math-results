import LongCycle.BinomialTail
import LongCycle.TransitionOccupancy
import Mathlib.Data.Nat.Choose.Central

noncomputable section
namespace LongCycle.Series
open Polynomial
open scoped BigOperators

/-- Maximum of the symmetric binomial point mass on the unit interval. -/
def centralHeight (a : ℕ) : ℝ := (a.centralBinom:ℝ)/(4:ℝ)^a

private theorem centralHeight_step (a : ℕ) :
    centralHeight (a+1) = (2*(a:ℝ)+1)/(2*((a:ℝ)+1)) * centralHeight a := by
  have h : ((a:ℝ)+1) * ((a+1).centralBinom:ℝ) =
      2*(2*(a:ℝ)+1)*(a.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ a
  unfold centralHeight
  rw [pow_succ]
  field_simp
  linarith

private theorem centralHeight_square (a : ℕ) : (3*(a:ℝ)+1)*(centralHeight a)^2 ≤ 1 := by
  induction a with
  | zero => norm_num [centralHeight]
  | succ a ih =>
    have h : (3*(a:ℝ)+4)*((2*(a:ℝ)+1)/(2*((a:ℝ)+1)))^2 ≤ 3*(a:ℝ)+1 := by
      rw [div_pow]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α:=ℝ) a]
    rw [centralHeight_step,Nat.cast_succ,mul_pow]
    have hm := mul_le_mul_of_nonneg_right h (sq_nonneg (centralHeight a))
    linarith only [hm,ih]

theorem centralHeight_le (a : ℕ) : centralHeight a ≤ 1/Real.sqrt (3*(a:ℝ)+1) := by
  apply (le_div_iff₀ (by positivity)).2
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt (by positivity),one_pow,mul_comm]
  exact centralHeight_square a

private theorem symmetric_mass (a : ℕ) (x : ℝ) :
    binMass (2*a) a x = (a.centralBinom:ℝ)*(x*(1-x))^a := by
  rw [Nat.centralBinom_eq_two_mul_choose,binMass,show 2*a-a = a by omega,mul_pow]
  ring

theorem symmetric_mass_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) (a : ℕ) :
    binMass (2*a) a x ≤ centralHeight a := by
  rw [symmetric_mass,centralHeight,div_eq_mul_inv,←inv_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by nlinarith [sq_nonneg (x-1/2)]) a

/-- A unimodal lattice sum is bounded by its beta integral times the number
of grid cells, plus the height of one ordinate. This includes odd grids with
the central mode strictly between two lattice sites. -/
theorem symmetric_mass_grid (a u : ℕ) (hu : 0 < u) :
    (∑ b ∈ Finset.range u, binMass (2*a) a ((b:ℝ)/u)) ≤
      (u:ℝ)/(2*(a:ℝ)+1) + centralHeight a := by
  let P := binTail (2*a+1) (a+1)
  let f := binMass (2*a) a
  let x (b : ℕ) : ℝ := (b:ℝ)/u
  let h := u/2
  let g (b : ℕ) := if b<h then f (x b) else f (x (b+1))
  let corr (b : ℕ) := if h<b then f (x b)-f (x h) else 0
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have xm {b : ℕ} (hb : b ≤ u) : x b ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) up.le,(div_le_one up).mpr (by exact_mod_cast hb)⟩
  have hd := binTail_derivative (2*a) a (by omega)
  have hderiv (z : ℝ) : deriv (fun y => P.eval y) z = (2*(a:ℝ)+1)*f z := by
    rw [Polynomial.deriv,show P.derivative = _ from hd,eval_mul,eval_C]
    simp [f,bernsteinPolynomial,binMass]
  have inc (b : ℕ) (hb : b<u) :
      (2*(a:ℝ)+1)*g b/u ≤ P.eval (x (b+1))-P.eval (x b) := by
    have hx₀ := xm hb.le
    have hx₁ := xm (show b+1≤u by omega)
    have hxy : x b < x (b+1) := (div_lt_div_iff_of_pos_right up).2 (by exact_mod_cast Nat.lt_succ_self b)
    have lower (z : ℝ) (hz : z ∈ Set.Icc (x b) (x (b+1))) : g b ≤ f z := by
      have hz₀ := hx₀.1.trans hz.1
      have hz₁ := hz.2.trans hx₁.2
      by_cases hl : b<h
      · simp only [g,if_pos hl,f,symmetric_mass]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply pow_le_pow_left₀ (mul_nonneg hx₀.1 (sub_nonneg.mpr hx₀.2))
        have hsum : x b + x (b+1) ≤ 1 := by
          dsimp [x]
          rw [←add_div,div_le_one up]
          exact_mod_cast (show b+(b+1)≤u by dsimp [h] at hl; omega)
        nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (show 0≤1-z-x b by linarith [hz.2])]
      · simp only [g,if_neg hl,f,symmetric_mass]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply pow_le_pow_left₀ (mul_nonneg hx₁.1 (sub_nonneg.mpr hx₁.2))
        have hsum : 1 ≤ x b + x (b+1) := by
          dsimp [x]
          rw [←add_div,one_le_div up]
          exact_mod_cast (show u≤b+(b+1) by dsimp [h] at hl; omega)
        nlinarith only [mul_nonneg (sub_nonneg.mpr hz.2) (show 0≤x (b+1)+z-1 by linarith [hz.1])]
    have hc := (convex_Icc (x b) (x (b+1))).mul_sub_le_image_sub_of_le_deriv
      P.differentiable.continuous.continuousOn P.differentiable.differentiableOn
      (C:=(2*(a:ℝ)+1)*g b) (fun z hz => by
        rw [hderiv]
        exact mul_le_mul_of_nonneg_left (lower z (interior_subset hz)) (by positivity))
      (x b) ⟨le_rfl,hxy.le⟩ (x (b+1)) ⟨hxy.le,le_rfl⟩ hxy.le
    have xx : x (b+1)-x b = 1/(u:ℝ) := by dsimp [x]; push_cast; ring
    simpa only [xx,mul_one_div] using hc
  have hsum := Finset.sum_le_sum (fun b hb => inc b (Finset.mem_range.mp hb))
  have h1 : x u=1 := div_self up.ne'
  have h0 : x 0=0 := by simp [x]
  have ha : P.eval 0=0 := binTail_zero _ _ (by omega)
  have hb : P.eval 1=1 := binTail_one _ _ (by omega)
  simp only [div_eq_mul_inv] at hsum
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_range_sub (fun b => P.eval (x b)),
    h0,h1,ha,hb,sub_zero,←div_eq_mul_inv] at hsum
  have hsum' := (div_le_iff₀ up).1 hsum
  have hgrid : ∑ b ∈ Finset.range u, g b ≤ (u:ℝ)/(2*(a:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hsum']
  have hg (b : ℕ) : g b = f (x b)+(corr (b+1)-corr b) := by
    rcases lt_trichotomy b h with hl | rfl | hr
    · simp [g,corr,hl,show ¬h<b+1 by omega,show ¬h<b by omega]
    · simp [g,corr]
    · simp [g,corr,hr,show h < b+1 by omega,show ¬b<h by omega]
  simp only [hg,Finset.sum_add_distrib,Finset.sum_range_sub corr] at hgrid
  have ch : corr 0 = 0 := by simp [corr]
  have cu : corr u = f (x u)-f (x h) := by
    dsimp [corr]
    rw [if_pos (show h<u by dsimp [h]; omega)]
  rw [ch,cu,sub_zero] at hgrid
  have hmax := symmetric_mass_le (xm (show h≤u by dsimp [h]; omega)) a
  have he := binMass_nonneg (xm (le_refl u)) (2*a) a
  change f (x h) ≤ centralHeight a at hmax
  change 0 ≤ f (x u) at he
  change ∑ b ∈ Finset.range u, f (x b) ≤ _
  linarith

/-- Uniform first-transition bound, using the exact occupancy identity.
The square of the peak is at most 1/(3k-2). -/
theorem first_transition_increment_sharp {k u : ℕ} (hk : 2 ≤ k) (hu : 0 < u) :
    relativeIncrement (2*k-1) k u ≤ (u:ℝ)/k + 2/Real.sqrt (3*(k:ℝ)-2) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [increment_first_transition hk hu,show 2*(a+1)-1=2*a+1 by omega,
    show 2*(a+1)-2=2*a by omega,Nat.succ_sub_one]
  push_cast
  rw [show 3*((a:ℝ)+1)-2=3*(a:ℝ)+1 by ring]
  have hgrid := (symmetric_mass_grid a u hu).trans (add_le_add_left (centralHeight_le a) _)
  have hb : (2*(a:ℝ)+1)/((a:ℝ)+1) ≤ 2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  calc
    _ ≤ (2*(a:ℝ)+1)/((a:ℝ)+1) *
        ((u:ℝ)/(2*(a:ℝ)+1)+1/Real.sqrt (3*(a:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hgrid (by positivity)
    _ = (u:ℝ)/((a:ℝ)+1) +
        ((2*(a:ℝ)+1)/((a:ℝ)+1)) * (1/Real.sqrt (3*(a:ℝ)+1)) := by
      rw [mul_add]
      congr 1
      field_simp
    _ ≤ _ := by
      rw [←mul_one_div 2]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hb (by positivity)) _

theorem first_transition_increment_le {k u : ℕ} (hk : 2 ≤ k) (hu : 0 < u) :
    relativeIncrement (2*k-1) k u ≤ (u:ℝ)/k + 2/Real.sqrt (k:ℝ) := by
  refine (first_transition_increment_sharp hk hu).trans (add_le_add_left ?_ _)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Real.sqrt_le_sqrt (by linarith))

/-- Decimal-free bounds convenient for the first conjectural pair past the
finite certificate. All k ≥ 129 obey the same constants. -/
theorem first_transition_increment_129 {k u : ℕ} (hk : 129 ≤ k) (hu : 0 < u) :
    relativeIncrement (2*k-1) k u ≤ (u:ℝ)/125 + 51/500 := by
  have hk' : (129:ℝ) ≤ k := by exact_mod_cast hk
  refine (first_transition_increment_sharp (by omega : 2 ≤ k) hu).trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith)
  · apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith))).2
    have hs := Real.sq_sqrt (show 0 ≤ 3*(k:ℝ)-2 by linarith)
    have hn := Real.sqrt_nonneg (3*(k:ℝ)-2)
    nlinarith [sq_nonneg (Real.sqrt (3*(k:ℝ)-2) - 1000/51)]

end LongCycle.Series

