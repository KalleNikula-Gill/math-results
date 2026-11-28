import LongCycle.FixedPhase
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
namespace LongCycle

open Complex Filter
open scoped Topology BigOperators NNReal

/-- All poles removed from a finite set, together with the genuine Taylor
coefficients of the balanced remainder. -/
theorem finite_pole_removal (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (D : Finset ℤ) :
    ∃ f : EntireRatio,
      (∀ z, f.den z = 0 ↔ ∃ d ∉ D, z = pole s d) ∧
      (∀ d ∉ D, deriv f.den (pole s d) ≠ 0 ∧
        f.residue (pole s d) = -pole s d * poleAmplitude k s d) ∧
      (∀ z, (∀ d, z ≠ pole s d) → f.value z = poleGenerator k s z -
        ∑ d ∈ D, geometricPart (pole s d) (poleAmplitude k s d) z) ∧
      ∀ n, iteratedDeriv n f.value 0 / (n.factorial : ℂ) =
        (scaledValue n k s : ℂ)/(n.factorial : ℂ) -
        ∑ d ∈ D, poleAmplitude k s d/(pole s d)^n := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨generatorRatio k s, ?_, ?_, ?_, ?_⟩
    · intro z
      simpa using denominator_zero_iff s z
    · intro d hd
      exact ⟨by rw [generatorRatio_deriv]; norm_num, generatorRatio_residue ..⟩
    · simp [EntireRatio.value, generatorRatio, poleGenerator]
    · intro n
      have h := complex_generator_deriv k s n 0
      rw [exponentialGenerator_coeff _ _ hk] at h
      change iteratedDeriv n (poleGenerator k s) 0 / _ = _
      simpa only [Finset.sum_empty,sub_zero,Complex.ofReal_zero] using
        congrArg (fun t : ℂ => t / (n.factorial : ℂ)) h
  | @insert d D hd ih =>
    obtain ⟨f, hden, hres, hval, hcoeff⟩ := ih
    let p := pole s d
    have fp : f.den p = 0 := (hden _).2 ⟨d,hd,rfl⟩
    have ds := hres d hd
    have zeroFree (z : ℂ) (hz : ∀ a, z ≠ pole s a) : f.den z ≠ 0 := by
      rintro h
      obtain ⟨a,_,eq⟩ := (hden z).1 h
      exact hz a eq
    have rem (z : ℂ) (hz : ∀ a, z ≠ pole s a) :
        (f.remove p).value z = f.value z -
          geometricPart p (poleAmplitude k s d) z := by
      rw [f.remove_value fp ds.1 (hz _) (zeroFree _ hz), ds.2]
      unfold geometricPart
      dsimp [p]
      rw [← neg_sub (pole s d) z, div_neg]
      ring
    refine ⟨f.remove p, ?_, ?_, ?_, ?_⟩
    · intro z
      by_cases h : z = p
      · subst z
        rw [f.den_remove_at]
        constructor
        · exact fun h => (ds.1 h).elim
        · rintro ⟨a,ha,he⟩
          exact (ha (Finset.mem_insert.mpr (Or.inl ((pole_injective s he).symm)))).elim
      · rw [f.den_remove fp h, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr h), hden]
        constructor
        · rintro ⟨a,ha,eq⟩
          exact ⟨a, (by simp only [Finset.mem_insert,not_or]; exact ⟨fun h' => h (eq.trans (congrArg (pole s) h')),ha⟩), eq⟩
        · rintro ⟨a,ha,eq⟩
          exact ⟨a, fun h' => ha (Finset.mem_insert_of_mem h'), eq⟩
    · intro a ha
      have haD : a ∉ D := fun h => ha (Finset.mem_insert_of_mem h)
      have sep : pole s a ≠ p := fun eq =>
        ha (Finset.mem_insert.mpr (Or.inl (pole_injective s eq)))
      have fq := (hden _).2 ⟨a,haD,rfl⟩
      obtain ⟨sa,ra⟩ := hres a haD
      exact ⟨by rw [f.der_remove_at_other fp fq sep]; exact div_ne_zero sa (sub_ne_zero.mpr sep),
        (f.residue_remove_at_other fp ds.1 fq sa sep).trans ra⟩
    · intro z hz
      rw [rem z hz, hval z hz, Finset.sum_insert hd]
      ring
    · intro n
      let T := geometricPart p (poleAmplitude k s d)
      have eq : (f.remove p).value =ᶠ[𝓝 (0:ℂ)] f.value - T := by
        filter_upwards [Metric.ball_mem_nhds (0:ℂ) (norm_pos_iff.mpr (pole_ne_zero s 0))] with z hz
        apply rem
        intro a e
        exact (show ‖z‖ < ‖pole s 0‖ by simpa using hz).not_ge (e ▸ nearest_pole s a)
      have cf : ContDiffAt ℂ n f.value 0 :=
        (f.hnum.contDiff.contDiffAt.div f.hden.contDiff.contDiffAt
          (zeroFree _ (fun a => (pole_ne_zero s a).symm)))
      have cp : ContDiffAt ℂ n T 0 := by
        unfold T geometricPart
        fun_prop (disch := simpa [p] using pole_ne_zero s d)
      rw [eq.iteratedDeriv_eq n, iteratedDeriv_sub cf cp, sub_div, hcoeff,
        Finset.sum_insert hd, geometricPart_deriv _ _ _ (pole_ne_zero s d).symm]
      simp only [sub_zero,pow_succ]
      have nf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [pole_ne_zero,nf]
      ring

/-- An interior simple fraction has zero Cauchy integral when sampling at any
other interior point. Both poles of the integrand lie inside the circle. -/
private theorem geometric_cauchy_zero {p w : ℂ} {r : ℝ}
    (hp : ‖p‖ < r) (hw : ‖w‖ < r) (hne : w ≠ p) (H : ℂ) :
    (∮ z in C(0, r), (z-w)⁻¹ * geometricPart p H z) = 0 := by
  have hr := (norm_nonneg p).trans_lt hp
  have ip : p ∈ Metric.ball (0:ℂ) r := by simpa using hp
  have iw : w ∈ Metric.ball (0:ℂ) r := by simpa using hw
  have cz (v : ℂ) (hv : ‖v‖ < r) : ContinuousOn (fun z : ℂ => (z-v)⁻¹) (Metric.sphere 0 r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (by
      intro z hz
      have vz : v ∉ Metric.sphere (0:ℂ) r := by simpa using hv.ne
      exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz vz))
  calc (∮ z in C(0, r), (z-w)⁻¹ * geometricPart p H z)
    _ = ∮ z in C(0, r), (H*p/(p-w))*((z-w)⁻¹ - (z-p)⁻¹) := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have hzr : ‖z‖ = r := by simpa using hz
      have hzp : z ≠ p := fun h => hp.ne (h ▸ hzr)
      have hzw : z ≠ w := fun h => hw.ne (h ▸ hzr)
      unfold geometricPart
      field_simp [sub_ne_zero.mpr hzw,sub_ne_zero.mpr hzp,
        sub_ne_zero.mpr hzp.symm,sub_ne_zero.mpr hne.symm]
      ring
    _ = 0 := by
      rw [circleIntegral.integral_const_mul,circleIntegral.integral_sub
        ((cz w hw).circleIntegrable hr.le) ((cz p hp).circleIntegrable hr.le),
        circleIntegral.integral_sub_inv_of_mem_ball ip,
        circleIntegral.integral_sub_inv_of_mem_ball iw]
      ring

/-- Contour moments of any finite sum of interior simple fractions vanish. -/
private theorem finite_geometric_cauchy_zero {s : ℝ} {r : ℝ} {w : ℂ}
    (D : Finset ℤ) (A : ℤ → ℂ) (hD : ∀ d ∈ D, ‖pole s d‖ < r)
    (hw : ‖w‖ < r) (hne : ∀ d, w ≠ pole s d) :
    let F := fun z : ℂ => (z-w)⁻¹ * ∑ d ∈ D, geometricPart (pole s d) (A d) z
    ContinuousOn F (Metric.sphere 0 r) ∧ (∮ z in C(0, r), F z) = 0 := by
  classical
  have hr := (norm_nonneg w).trans_lt hw
  have ne' (v : ℂ) (hv : ‖v‖ < r) (z : ℂ) (hz : z ∈ Metric.sphere 0 r) : z ≠ v := by
    have eq : ‖z‖ = r := by simpa using hz
    exact fun e => hv.ne (e ▸ eq)
  induction D using Finset.induction_on with
  | empty => simp [continuousOn_const,circleIntegral]
  | @insert d D hd ih =>
    have hp := hD d (Finset.mem_insert_self d D)
    obtain ⟨cS,zS⟩ := ih (fun a ha => hD a (Finset.mem_insert_of_mem ha))
    let T := fun z => (z-w)⁻¹ * geometricPart (pole s d) (A d) z
    have cT : ContinuousOn T (Metric.sphere 0 r) := by
      unfold T geometricPart
      exact ((continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz => sub_ne_zero.mpr (ne' w hw z hz))).mul
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          (fun z hz => sub_ne_zero.mpr (ne' _ hp z hz).symm))
    simp only [Finset.sum_insert hd,mul_add]
    exact ⟨cT.add cS, by rw [circleIntegral.integral_add
      (cT.circleIntegrable hr.le) (cS.circleIntegrable hr.le), zS,
      geometric_cauchy_zero hp hw (hne d)]; simp⟩

/-- The Cauchy series on a circle avoiding the poles agrees exactly with the
Taylor coefficients after subtracting every interior pole. -/
theorem contour_series_coeff {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (D : Finset ℤ) (r : ℝ≥0)
    (hr : 0 < r) (hD : ∀ d, d ∈ D ↔ ‖pole s d‖ < r) (free : ∀ d, ‖pole s d‖ ≠ r) :
    cauchyPowerSeries (poleGenerator k s) 0 r =
      FormalMultilinearSeries.ofScalars ℂ (fun n =>
        (scaledValue n k s : ℂ)/(n.factorial : ℂ) -
        ∑ d ∈ D, poleAmplitude k s d/(pole s d)^n) := by
  classical
  have hr' : (0:ℝ) < r := hr
  let B := poleGenerator k s
  obtain ⟨f,hden,_,hval,hcoeff⟩ := finite_pole_removal k hk s D
  have hreg : DifferentiableOn ℂ f.value (Metric.closedBall 0 (r:ℝ)) := by
    intro z hz
    have nz : f.den z ≠ 0 := by
      rintro h
      obtain ⟨d,hd,rfl⟩ := (hden _).mp h
      exact hd ((hD d).2 ((show ‖pole s d‖ ≤ r by simpa using hz).lt_of_ne (free d)))
    exact ((f.hnum z).div (f.hden z) nz).differentiableWithinAt
  have boundary (z : ℂ) (hz : z ∈ Metric.sphere 0 (r:ℝ)) (d : ℤ) : z ≠ pole s d :=
    fun e => free d (e ▸ (by simpa using hz : ‖z‖ = r))
  have cB : ContinuousOn B (Metric.sphere 0 (r:ℝ)) := by
    intro z hz
    apply (poleGenerator_holomorphic _).continuousAt.continuousWithinAt
    rintro bad
    obtain ⟨a,eq⟩ := (denominator_zero_iff s z).mp bad
    exact boundary _ hz _ eq
  have pB := (hasFPowerSeriesOn_cauchy_integral (cB.circleIntegrable hr'.le) hr).hasFPowerSeriesAt
  have pf := (hreg.hasFPowerSeriesOnBall hr).analyticAt.hasFPowerSeriesAt
  rw [show (fun n => iteratedDeriv n f.value (0:ℂ) / (n.factorial:ℂ)) = _ from funext hcoeff] at pf
  apply pB.eq_formalMultilinearSeries_of_eventually pf
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (lt_min hr' (norm_pos_iff.mpr (pole_ne_zero s 0)))] with w hw
  have hw' : ‖w‖ < (r:ℝ) ∧ ‖w‖ < ‖pole s 0‖ := by simpa using hw
  have wn (a : ℤ) : w ≠ pole s a := fun e => hw'.2.not_ge (e ▸ nearest_pole s a)
  have ⟨cS,zS⟩ := finite_geometric_cauchy_zero D (poleAmplitude k s)
    (fun d hd => (hD d).mp hd) hw'.1 wn
  have hcw : ContinuousOn (fun z : ℂ => (z-w)⁻¹) (Metric.sphere 0 (r:ℝ)) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (by
      intro z hz
      have hn : w ∉ Metric.sphere (0:ℂ) (r:ℝ) := by simpa using hw'.1.ne
      exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hn))
  have cf := hreg.continuousOn.mono Metric.sphere_subset_closedBall
  have eq : (∮ z in C(0, (r:ℝ)), (z-w)⁻¹ • B z) =
      ∮ z in C(0, (r:ℝ)), (z-w)⁻¹ • f.value z := by
    calc
      _ = ∮ z in C(0, (r:ℝ)), (z-w)⁻¹*f.value z +
          (z-w)⁻¹ * ∑ d ∈ D, geometricPart (pole s d) (poleAmplitude k s d) z := by
        apply circleIntegral.integral_congr hr'.le
        intro z hz
        dsimp only
        rw [hval z (boundary z hz)]
        change (z-w)⁻¹ * poleGenerator k s z = _
        ring
      _ = _ := by
        rw [circleIntegral.integral_add ((hcw.mul cf).circleIntegrable hr'.le)
          (cS.circleIntegrable hr'.le), zS, add_zero]
        rfl
  rw [eq, hreg.circleIntegral_sub_inv_smul (by simpa using hw'.1)]
  rw [inv_smul_smul₀]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

/-- On every admissible moving contour the full residue error is bounded by the
boundary maximum of the actual generator with the factor (R/r)^n. -/
theorem angular_finite_pole_cauchy {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (D : Finset ℤ)
    (r : ℝ≥0) (hr : 0 < r) (hD : ∀ d, d ∈ D ↔ ‖pole s d‖ < r)
    (free : ∀ d, ‖pole s d‖ ≠ r) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖poleGenerator k s z‖ ≤ M) (n : ℕ) :
    ‖(angularValue n k s : ℂ) -
      ∑ d ∈ D, poleAmplitude k s d * ((‖pole s 0‖:ℂ)/pole s d)^n‖ ≤
      M * (‖pole s 0‖ / r)^n := by
  classical
  have hr' : (0:ℝ) < r := hr
  have cB : ContinuousOn (poleGenerator k s) (Metric.sphere 0 (r:ℝ)) := by
    intro z hz
    apply (poleGenerator_holomorphic _).continuousAt.continuousWithinAt
    rintro bad
    obtain ⟨d,e⟩ := (denominator_zero_iff s z).mp bad
    exact free d (e ▸ (by simpa using hz : ‖z‖ = r))
  have cθ : Continuous (fun θ : ℝ => ‖poleGenerator k s (circleMap 0 r θ)‖) :=
    (cB.comp_continuous (continuous_circleMap ..)
      (fun θ => circleMap_mem_sphere _ hr'.le θ)).norm
  have havg := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
    (cθ.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
    (fun θ _ => hM (circleMap 0 r θ) (by simp))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at havg
  have h := norm_cauchyPowerSeries_le (poleGenerator k s) 0 r n
  rw [contour_series_coeff hk s D r hr hD free,FormalMultilinearSeries.ofScalars_norm,
    abs_of_pos hr'] at h
  have hc := h.trans (mul_le_mul_of_nonneg_right
    (show (2 * Real.pi)⁻¹ * _ ≤ M by
      rw [← div_eq_inv_mul,div_le_iff₀ Real.two_pi_pos]
      linarith only [havg]) (pow_nonneg (inv_nonneg.mpr hr'.le) n))
  let R : ℝ := ‖pole s 0‖
  have eq : (angularValue n k s : ℂ) -
      ∑ d ∈ D, poleAmplitude k s d * ((R:ℂ)/pole s d)^n =
      (R:ℂ)^n * ((scaledValue n k s : ℂ)/(n.factorial:ℂ) -
        ∑ d ∈ D, poleAmplitude k s d / (pole s d)^n) := by
    simp only [R,angularValue,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_natCast,mul_sub,Finset.mul_sum,div_pow]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro d hd
      ring
  rw [eq,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  convert mul_le_mul_of_nonneg_left hc (pow_nonneg (norm_nonneg (pole s 0)) n) using 1
  rw [div_eq_mul_inv,mul_pow]
  ring

end LongCycle
