import LongCycle.TiltUniformInputs
import LongCycle.PrincipalAmplitudeLower
import LongCycle.TiltRemainder

noncomputable section
namespace LongCycle.Tilt
open Complex
open scoped BigOperators

def retainedSum (k : ℕ) (s : ℝ) (m : ℕ) : ℂ :=
  ∑ i ∈ retainedSet k s, poleAmplitude k s i * normalizedPole s i^m

private theorem retained_shift (k n : ℕ) (s : ℝ) (c : ℂ) :
    (∑ i∈retainedSet k s, (normalizedPole s i-c)*normalizedPole s i^n*poleAmplitude k s i) =
      retainedSum k s (n+1)-c*retainedSum k s n := by
  unfold retainedSum
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

def principalScale (k : ℕ) (s : ℝ) := 2*‖poleAmplitude k s 0‖

theorem principalScale_pos (k : ℕ) (s : ℝ) : 0<principalScale k s :=
  mul_pos (by norm_num) (norm_pos_iff.mpr (poleAmplitude_ne_zero k s 0))

theorem principalScale_lower_large {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) (hc : s≤2*(k:ℝ)) :
    1/((k:ℝ)*principalScale k s)≤Real.exp ((33/10)*maxInteraction ((n:ℝ)/k)) := by
  convert principal_amplitude_lower (show 3≤k by omega) hs (tiltParameter k) (tiltMass k)
    (tilt_gt_one (by omega)) (tilt_prefix (by omega)) (retainedSet k s) (mem_retainedSet k s)
    (budgetEnvelope k n) (budget_zero hk hl hs ht hc) (maxInteraction ((n:ℝ)/k))
    (fun j ne => factor_cost hk hs hc j ne) (fun S => interaction_large_ratio hk hl hs ht hc S 0)
    using 1
  unfold principalScale
  ring

private theorem normalized_budget {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) (hc : s≤2*(k:ℝ)) :
    budgetEnvelope k n / tiltParameter k^n ≤ principalScale k s *(63/1000) := by
  let L := (n:ℝ)/k
  let U := maxInteraction L
  let H := principalScale k s
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lp : 0≤L := by dsimp [L]; positivity
  have hp : 0<H := principalScale_pos k s
  have hL : 64≤L := (le_div_iff₀ kp).2 (by exact_mod_cast hl)
  have norm := principalScale_lower_large hk hl hs ht hc
  have target : (budgetEnvelope k n / tiltParameter k^n)/H ≤ 63/1000 := by
    calc
      _ = (1/((k:ℝ)*H))*((15/2)*(27/10)*L*Real.exp ((15/2)*U-L/2)) := by
        rw [tilt_power,Real.exp_sub]
        have id : (n:ℝ)/(2*(k:ℝ))=L/2 := by dsimp [L]; ring
        rw [id]
        change (((15/2/(k:ℝ))*((27/10)*L)*Real.exp ((15/2)*U))/Real.exp (L/2))/H=_
        ring
      _ ≤ Real.exp ((33/10)*U)*((15/2)*(27/10)*L*Real.exp ((15/2)*U-L/2)) :=
        mul_le_mul_of_nonneg_right norm (by positivity)
      _ = (15/2)*(27/10)*L*Real.exp ((54/5)*U-L/2) := by
        rw [show (54/5)*U-L/2=(33/10)*U+((15/2)*U-L/2) by ring,Real.exp_add]
        ring
      _ ≤ _ := (scalar_product_tilt hL).le
  exact ((div_le_iff₀ hp).mp target).trans_eq (mul_comm _ _)

private theorem singleton_cost {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) (hc : s≤2*(k:ℝ)) :
    ‖(Real.cos (principalAngle s):ℂ)*(cycleDelta k (n+1):ℂ)*polePowerSum s n‖ ≤
      principalScale k s*Real.sin (principalAngle s)*(1/1000000) := by
  let L := (n:ℝ)/k
  let U := maxInteraction L
  let H := principalScale k s
  let y := Real.sin (principalAngle s)
  let R := ‖pole s 0‖
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hL : 64≤L := (le_div_iff₀ kp).2 (by exact_mod_cast hl)
  have Lp : 0<L := by linarith only [hL]
  have hp : 0<H := principalScale_pos k s
  have yp : 0<y := sin_principalAngle_pos s
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have cy : y=Real.pi/R := by
    rw [show y=Real.sin (pole s 0).arg from congrArg Real.sin (principalAngle_arg hs),Complex.sin_arg]
    simp [pole,R]
  have nq := polePowerSum_bound hk hl hs ht
  have qL : ‖polePowerSum s n‖/L ≤ 27/10 := (div_le_iff₀ Lp).2 nq
  have dlt := large_delta_bound hk hl
  let f := ((⌊L⌋₊-1).factorial:ℝ)
  have fp : 0<f := by dsimp [f]; positivity
  have u := principalScale_lower_large hk hl hs ht hc
  have rad := interaction_radius hk hs hc
  have x : ‖(Real.cos (principalAngle s):ℂ)*(cycleDelta k (n+1):ℂ)*polePowerSum s n‖/(H*y)≤1/1000000 := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |cycleDelta k (n+1)| * ‖polePowerSum s n‖/(H*y) := by
        gcongr
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
      _ = ((n:ℝ)*k*|cycleDelta k (n+1)|)*(‖polePowerSum s n‖/L)*
            (1/((k:ℝ)*H))*(R/(Real.pi*k)) := by
        rw [cy]
        dsimp only [L]
        field_simp [kp.ne',np.ne',rp.ne',Real.pi_pos.ne',hp.ne']
      _ ≤ (1/f)*(27/10)*Real.exp ((33/10)*U)*(129/200) := by
        gcongr
      _ = (27/10)*(129/200)*Real.exp ((33/10)*U)/f := by ring
      _ ≤ _ := (singleton_scalar hL).le
  simpa only [mul_comm (1/1000000:ℝ)] using (div_le_iff₀ (mul_pos hp yp)).mp x

/-- Normalized errors against *all* retained residues for the true enumerator.
The constants include the value-index shift and the one-step singleton correction. -/
theorem retained_cutoff_errors {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) (hc : s≤2*(k:ℝ)) :
    ‖(angularValue n k s:ℂ)-retainedSum k s n‖ ≤ principalScale k s*(67/1000) ∧
    ‖(angularValue (n+1) k s:ℂ)-(Real.cos (principalAngle s):ℂ)*(angularValue n k s:ℂ)-
      (retainedSum k s (n+1)-(Real.cos (principalAngle s):ℂ)*retainedSum k s n)‖ ≤
      principalScale k s*Real.sin (principalAngle s)*(64/1000) := by
  let b := budgetEnvelope k n
  let t := tiltParameter k
  let H := principalScale k s
  let y := Real.sin (principalAngle s)
  let c : ℂ := Real.cos (principalAngle s)
  have hp : 0<H := principalScale_pos k s
  have yp : 0<y := sin_principalAngle_pos s
  have tp : 1<t := tilt_gt_one (by omega)
  have v := angular_retained_bound (show 3≤k by omega) hs t (tiltMass k) tp (tilt_prefix (by omega))
    (retainedSet k s) (mem_retainedSet k s) b (budget_zero hk hl hs ht hc)
    (n:=n-1) (by omega) 0 b (budget_zero hk hl hs ht hc)
  have w := angular_retained_bound (show 3≤k by omega) hs t (tiltMass k) tp (tilt_prefix (by omega))
    (retainedSet k s) (mem_retainedSet k s) b (budget_zero hk hl hs ht hc)
    (n:=n) (by omega) c (b*y) (budget_difference hk hl hs ht hc)
  rw [retained_shift] at v w
  simp only [zero_mul,sub_zero,show n-1+1=n by omega] at v
  have main : b/t^n ≤ H*(63/1000) := normalized_budget hk hl hs ht hc
  constructor
  · apply v.trans
    have step : t≤21/20 := exp_degree_step hk
    calc
      _ = (b/t^n)*t := by
        conv_rhs => rw [show n=n-1+1 by omega,pow_succ]
        field_simp [(zero_lt_one.trans tp).ne']
      _ ≤ (H*(63/1000))*(21/20) := mul_le_mul main step (zero_lt_one.trans tp).le (by positivity)
      _ ≤ _ := by linarith only [hp]
  · let z := (angularValue (n+1) k s:ℂ)-c*(angularValue n k s:ℂ)-
        (retainedSum k s (n+1)-c*retainedSum k s n)
    let d := c*(cycleDelta k (n+1):ℂ)*polePowerSum s n
    have cost : ‖z-d‖≤b*y/t^n := by
      convert w using 2
      dsimp only [z,d]
      ring
    have extra := singleton_cost hk hl hs ht hc
    have tri : ‖z‖≤‖z-d‖+‖d‖ := by simpa only [sub_add_cancel] using norm_add_le (z-d) d
    have bm := mul_le_mul_of_nonneg_right main yp.le
    apply tri.trans
    change ‖z-d‖+‖d‖≤H*y*(64/1000)
    change ‖d‖≤H*y*(1/1000000) at extra
    rw [show b*y/t^n=(b/t^n)*y by ring] at cost
    nlinarith only [cost,extra,bm,mul_pos hp yp]
end LongCycle.Tilt
