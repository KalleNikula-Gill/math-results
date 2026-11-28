import LongCycle.Generator
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace LongCycle
open Polynomial Complex
open scoped BigOperators ContDiff Topology

def poleGenerator (k : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  (1+(Real.exp (-s):ℂ))*Complex.exp (-(((truncatedCycles k s).map Complex.ofRealHom).eval z))/
    (1+Complex.exp (z-s))

theorem poleGenerator_real (k : ℕ) (s x : ℝ) :
    poleGenerator k s (x:ℂ) = (exponentialGenerator k s x:ℂ) := by
  have hv : ((truncatedCycles k s).map Complex.ofRealHom).eval (x:ℂ) =
      (((truncatedCycles k s).eval x:ℝ):ℂ) := by
    rw [eval_map]; exact eval₂_at_apply _ _
  simp [poleGenerator,exponentialGenerator,hv,Complex.ofReal_exp]

theorem poleGenerator_holomorphic {k : ℕ} {s : ℝ} {z : ℂ} (h : 1+Complex.exp (z-s) ≠ 0) :
    DifferentiableAt ℂ (poleGenerator k s) z := by
  let p := (truncatedCycles k s).map Complex.ofRealHom
  have hp := p.differentiableAt (x:=z)
  unfold poleGenerator
  have ht : DifferentiableAt ℂ (fun w : ℂ => 1+Complex.exp (w-s)) z := by fun_prop
  have co : DifferentiableAt ℂ (fun _ : ℂ => 1+(Real.exp (-s):ℂ)) z := by fun_prop
  exact (co.mul (Complex.differentiableAt_exp.comp z hp.neg)).div ht h

theorem denominator_zero_iff (s : ℝ) (z : ℂ) :
    1+Complex.exp (z-s)=0 ↔ ∃ d : ℤ, z=pole s d := by
  constructor
  · intro h
    have hx : Complex.exp (z-s) = Complex.exp ((Real.pi:ℂ)*I) := by
      rw [Complex.exp_pi_mul_I]; linear_combination h
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hx
    refine ⟨-n,?_⟩
    simp only [pole,Int.cast_neg]
    linear_combination hn
  · rintro ⟨d,rfl⟩
    have he : Complex.exp (pole s d-s)=Complex.exp ((Real.pi:ℂ)*I) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr; refine ⟨-d,?_⟩
      simp [pole]; ring
    simp [he]

theorem nearest_pole (s : ℝ) (d : ℤ) : ‖pole s 0‖ ≤ ‖pole s d‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : (1:ℝ)≤|1-2*(d:ℝ)| := by
    have odd : (1:ℤ)≤|1-2*d| := by
      rcases le_or_gt d 0 with h | h
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    exact_mod_cast odd
  rw [radius_sq,Complex.sq_norm,Complex.normSq_apply]
  have q := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr h
  rw [sq_abs,one_pow] at q
  simp [pole]
  nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg Real.pi)]

theorem complex_generator_deriv (k : ℕ) (s : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (poleGenerator k s) (x:ℂ) =
      ((iteratedDeriv n (exponentialGenerator k s) x:ℝ):ℂ) := by
  let D := {z : ℂ | 1+Complex.exp (z-s)≠0}
  have op : IsOpen D := isOpen_ne_fun (by fun_prop : Continuous (fun z : ℂ => 1+Complex.exp (z-s))) continuous_const
  have hc : DifferentiableOn ℂ (poleGenerator k s) D :=
    fun _z hz => (poleGenerator_holomorphic hz).differentiableWithinAt
  have mem (y : ℝ) : (y:ℂ)∈D := by
    change (1:ℂ)+Complex.exp ((y:ℂ)-(s:ℂ))≠0
    rw [←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_add]
    exact_mod_cast (show 1+Real.exp (y-s)≠0 by positivity)
  have iter (n : ℕ) (y : ℝ) : AnalyticAt ℂ (iteratedDeriv n (poleGenerator k s)) (y:ℂ) := by
    induction n with
    | zero => simpa using (hc.analyticOnNhd op _ (mem y))
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have smooth (l : ℕ) : ContDiff ℝ l (exponentialGenerator k s) := by
    have hp := poly_eval_contDiff (truncatedCycles k s) l
    unfold exponentialGenerator
    fun_prop (disch := first | positivity | intro z; positivity)
  induction n generalizing x with
  | zero => simp [poleGenerator_real]
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have h := (iter n x).differentiableAt.hasDerivAt.comp_ofReal
    rw [show (fun y : ℝ => iteratedDeriv n (poleGenerator k s) (y:ℂ))=
      (fun y : ℝ => ((iteratedDeriv n (exponentialGenerator k s) y:ℝ):ℂ)) from funext ih] at h
    exact h.unique (((smooth (n+1)).differentiable_iteratedDeriv' n x).hasDerivAt.ofReal_comp)

/-- The manuscript’s meromorphic expression as a converging complex exponential
generating series throughout the disk bounded by the first pole pair. -/
theorem poleGenerator_hasSum (k : ℕ) (hk : 2≤k) (s : ℝ) {z : ℂ} (hz : ‖z‖<‖pole s 0‖) :
    HasSum (fun n : ℕ => ((scaledValue n k s:ℝ):ℂ)*z^n/(n.factorial:ℂ)) (poleGenerator k s z) := by
  have hd : DifferentiableOn ℂ (poleGenerator k s) (Metric.ball 0 ‖pole s 0‖) := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt; apply poleGenerator_holomorphic
    intro bad
    obtain ⟨d,rfl⟩ := (denominator_zero_iff _ _).mp bad
    exact (not_lt.mpr (nearest_pole s d)) (by simpa using hx)
  have h := Complex.hasSum_taylorSeries_on_ball hd (show z∈Metric.ball 0 ‖pole s 0‖ by simpa using hz)
  apply h.congr_fun
  intro n
  have hc := complex_generator_deriv k s n 0
  rw [exponentialGenerator_coeff _ _ hk] at hc
  simp only [Complex.ofReal_zero] at hc
  simp [hc,div_eq_mul_inv]
  ring


/-- Amplitude multiplying the geometric-series contribution of one simple pole. -/
def poleAmplitude (k : ℕ) (s : ℝ) (d : ℤ) : ℂ :=
  (1+(Real.exp (-s):ℂ))*Complex.exp (-(((truncatedCycles k s).map Complex.ofRealHom).eval (pole s d)))/
    pole s d

theorem poleAmplitude_ne_zero (k : ℕ) (s : ℝ) (d : ℤ) : poleAmplitude k s d ≠ 0 := by
  have h : (1+(Real.exp (-s):ℂ)) ≠ 0 := by
    exact_mod_cast (show 1+Real.exp (-s)≠0 by positivity)
  exact div_ne_zero (mul_ne_zero h (Complex.exp_ne_zero _)) (pole_ne_zero s d)

/-- The amplitude is an actual normalized residue of the generating function. -/
theorem poleAmplitude_limit (k : ℕ) (s : ℝ) (d : ℤ) :
    Filter.Tendsto (fun z : ℂ => (1-z/pole s d)*poleGenerator k s z)
      (𝓝[≠] (pole s d)) (𝓝 (poleAmplitude k s d)) := by
  let r := pole s d
  let B (z : ℂ) := 1+Complex.exp (z-s)
  let P := (truncatedCycles k s).map Complex.ofRealHom
  let N (z : ℂ) := (1+(Real.exp (-s):ℂ))*Complex.exp (-P.eval z)
  have zero : B r=0 := (denominator_zero_iff s r).mpr ⟨d,rfl⟩
  have ex : Complex.exp (r-s)= -1 := by change 1+Complex.exp (r-s)=0 at zero; linear_combination zero
  have der : HasDerivAt B (-1:ℂ) r := by
    have de : HasDerivAt (fun z : ℂ => Complex.exp (z-s)) (-1) r := by
      simpa only [ex, id_eq, mul_one] using
        ((Complex.hasDerivAt_exp (r-s)).comp r ((hasDerivAt_id r).sub_const (s:ℂ)))
    exact de.const_add 1
  have ratio : Filter.Tendsto (fun z : ℂ => (z-r)/B z) (𝓝[≠] r) (𝓝 (-1)) := by
    have lim := (hasDerivAt_iff_tendsto_slope.mp der).inv₀ (by norm_num)
    simpa [slope_def_field,zero] using lim
  have num : Continuous N := continuous_const.mul (Complex.continuous_exp.comp P.differentiable.continuous.neg)
  have h := (ratio.mul num.continuousAt.continuousWithinAt).div_const (-r)
  rw [show (-1)*N r/(-r)=poleAmplitude k s d by change (-1)*N r/(-r)=N r/r; ring] at h
  apply h.congr'
  filter_upwards [] with z
  change (z-r)/B z*N z/(-r) = (1-z/r)*(N z/B z)
  by_cases bz : B z=0
  · simp [bz]
  · field_simp [bz,show r≠0 from pole_ne_zero _ _]; ring

end LongCycle
