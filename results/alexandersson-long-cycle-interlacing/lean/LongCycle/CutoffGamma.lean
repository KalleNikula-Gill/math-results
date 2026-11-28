import LongCycle.PhaseDerivative
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section
namespace LongCycle
open Real Set
open scoped BigOperators

/-- The Poisson mass as a function of its nonnegative parameter. -/
def gammaAtom (m : ℕ) (x : ℝ) := Real.exp (-x)*x^m/(m.factorial:ℝ)

def gammaTail (m : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (m+1), gammaAtom j x

theorem gammaAtom_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gammaAtom m x := by
  unfold gammaAtom
  positivity

theorem gammaAtom_succ_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (gammaAtom (m+1))
      (Real.exp (-x)*x^m*((m:ℝ)+1-x)/((m+1).factorial:ℝ)) x := by
  have h := (((hasDerivAt_id x).neg.exp.mul ((hasDerivAt_id x).fun_pow (m+1))).div_const
    ((m+1).factorial:ℝ))
  convert h using 1
  change _ = (Real.exp (-x)*(-1)*x^(m+1)+Real.exp (-x)*(((m+1:ℕ):ℝ)*x^m*1)) / _
  push_cast
  ring

theorem gammaTail_deriv (m : ℕ) (x : ℝ) : HasDerivAt (gammaTail m) (-gammaAtom m x) x := by
  induction m with
  | zero =>
    convert (hasDerivAt_id x).neg.exp using 1
    · ext t; simp [gammaTail,gammaAtom]
    · simp [gammaAtom]
  | succ m ih =>
    convert ih.add (gammaAtom_succ_deriv m x) using 1
    · ext t; rw [gammaTail,Finset.sum_range_succ]; rfl
    · unfold gammaAtom
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      field_simp [Nat.factorial_ne_zero,show (m:ℝ)+1≠0 by positivity]
      ring

theorem gammaAtom_unimodal (a : ℕ) :
    MonotoneOn (gammaAtom (a+1)) (Icc 0 ((a:ℝ)+1)) ∧
    AntitoneOn (gammaAtom (a+1)) (Ici ((a:ℝ)+1)) := by
  have hc : Continuous (gammaAtom (a+1)) := continuous_iff_continuousAt.2
    (fun x => (gammaAtom_succ_deriv a x).continuousAt)
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
      (fun x _ => (gammaAtom_succ_deriv a x).hasDerivWithinAt)
    intro x hx
    obtain ⟨h0,hx⟩ := interior_subset hx
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg h0 _))
      (sub_nonneg.mpr hx)) (by positivity)
  · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hc.continuousOn
      (fun x _ => (gammaAtom_succ_deriv a x).hasDerivWithinAt)
    intro x hx
    have hx' : (a:ℝ)+1 ≤ x := interior_subset hx
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)) (sub_nonpos.mpr hx'))
      (by positivity)

/-- Mesh comparison by summing the mean-value bound for the Poisson tail.
The single peak correction is independent of the location of the mesh. -/
theorem gamma_mesh_bound {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0<s) :
    Summable (fun i : ℕ => gammaAtom m (s*i)) ∧
      (∑' i : ℕ, gammaAtom m (s*i)) ≤ 1/s+gammaAtom m m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  let q : ℝ := (a:ℝ)+1
  let f := gammaAtom (a+1)
  let T := gammaTail (a+1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨inc,dec⟩ := gammaAtom_unimodal a
  let A (x : ℝ) := f (max x q)
  have split (x : ℝ) : f x = f (min x q)+A x-f q := by
    by_cases hx : x≤q
    · simp [A,min_eq_left hx,max_eq_right hx]
    · simp [A,min_eq_right (le_of_not_ge hx),max_eq_left (le_of_not_ge hx)]
  have step (i : ℕ) :
      s*f (s*i) ≤ T (s*i)-T (s*(i+1))+s*(A (s*i)-A (s*(i+1))) := by
    let x := s*(i:ℝ)
    let y := s*((i:ℝ)+1)
    have hxy : x<y := by dsimp [x,y]; nlinarith only [hs]
    have hx : 0≤x := by dsimp [x]; positivity
    have hT (v : ℝ) := gammaTail_deriv (a+1) v
    obtain ⟨z,⟨hxz,hzy⟩,hz⟩ := exists_deriv_eq_slope T hxy
      (fun v _ => (hT v).continuousAt.continuousWithinAt)
      (fun v _ => (hT v).differentiableAt.differentiableWithinAt)
    rw [(hT z).deriv,eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hz
    have hmin := inc (show min x q ∈ Icc 0 q from ⟨le_min hx hq,min_le_right _ _⟩)
      (show min z q ∈ Icc 0 q from ⟨le_min (hx.trans hxz.le) hq,min_le_right _ _⟩)
      (min_le_min_right q hxz.le)
    have hmax := dec (show max z q ∈ Ici q from le_max_right z q)
      (show max y q ∈ Ici q from le_max_right y q) (max_le_max_right q hzy.le)
    change f (min x q) ≤ f (min z q) at hmin
    change A y ≤ A z at hmax
    have hdiff : f x-f z ≤ A x-A y := by linarith only [split x,split z,hmin,hmax]
    have sy : y-x=s := by dsimp [x,y]; ring
    rw [sy] at hz
    change s*f x ≤ T x-T y+s*(A x-A y)
    nlinarith only [mul_le_mul_of_nonneg_left hdiff hs.le,hz]
  have grid (N : ℕ) : ∑ i ∈ Finset.range N, s*f (s*i) ≤
      T 0-T (s*N)+s*(A 0-A (s*N)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linarith only [ih,step N]
  have T0 : T 0=1 := by
    simp [T,gammaTail,gammaAtom,Finset.sum_range_succ',zero_pow]
  have A0 : A 0=f q := by simp [A,max_eq_right hq]
  have all (N : ℕ) : ∑ i ∈ Finset.range N, f (s*i) ≤ 1/s+f q := by
    have h := grid N
    rw [←Finset.mul_sum,T0,A0] at h
    have tn : 0 ≤ T (s*N) := Finset.sum_nonneg fun j _ => gammaAtom_nonneg j (by positivity)
    have an : 0 ≤ A (s*N) := gammaAtom_nonneg _ (hq.trans (le_max_right _ _))
    have u : s*(1/s)=1 := by field_simp
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith only [h,tn,mul_nonneg hs.le an,u]
  have pos (i : ℕ) : 0 ≤ f (s*i) := gammaAtom_nonneg _ (by positivity)
  refine ⟨summable_of_sum_range_le pos all,?_⟩
  simpa [q,f] using Real.tsum_le_of_sum_range_le pos all

/-- The numerical 0.4 peak constant follows from the lower Stirling bound. -/
theorem gamma_peak_bound {m : ℕ} (hm : 1 ≤ m) :
    gammaAtom m m ≤ (2/5)/Real.sqrt m := by
  have hm' : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hsr := Stirling.le_factorial_stirling m
  have hex : (Real.exp 1)^m = Real.exp (m:ℝ) := by rw [←Real.exp_nat_mul]; norm_num
  rw [div_pow,hex,div_eq_mul_inv,←Real.exp_neg] at hsr
  unfold gammaAtom
  have hfac : (0:ℝ) < m.factorial := by positivity
  have hroot := Real.sqrt_pos.mpr hm'
  rw [div_le_iff₀ hfac,←mul_div_right_comm,le_div_iff₀ hroot]
  have r2 := Real.sq_sqrt (show 0 ≤ 2*Real.pi*(m:ℝ) by positivity)
  have r1 := Real.sq_sqrt hm'.le
  have hpi : (25:ℝ)/8 ≤ Real.pi := (by norm_num : (25:ℝ)/8 ≤ 3.14).trans Real.pi_gt_d2.le
  have lower : 5/2*Real.sqrt m ≤ Real.sqrt (2*Real.pi*m) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,r1,r2]
    nlinarith only [mul_le_mul_of_nonneg_right hpi hm'.le]
  have p : 0 ≤ Real.exp (-(m:ℝ))*(m:ℝ)^m := by positivity
  nlinarith only [hsr,mul_le_mul_of_nonneg_right lower p]

end LongCycle
