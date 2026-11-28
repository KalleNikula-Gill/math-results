import LongCycle.UniformContour
import LongCycle.EndpointPhase
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace LongCycle
open Complex Filter
open scoped NNReal BigOperators Topology

/-- A circle through an even multiple of π on the vertical pole line. -/
def evenOrdinate (s : ℝ) : ℝ := 2 * Real.pi * (⌈s/(4*Real.pi)⌉₊ : ℝ)
def movingRadius (s : ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (s^2 + evenOrdinate s ^2),Real.sqrt_nonneg _⟩

theorem moving_radius_geometry {s : ℝ} (hs : 100 ≤ s) :
    11/10*‖pole s 0‖ ≤ movingRadius s ∧ (movingRadius s : ℝ) ≤ 6/5*s ∧
      ∀ d, 1/2 ≤ |(movingRadius s:ℝ)-‖pole s d‖| := by
  let J := ⌈s/(4*Real.pi)⌉₊
  let y := evenOrdinate s
  let r : ℝ := movingRadius s
  have sp : 0 < s := by linarith
  have rr : r^2 = s^2+y^2 := Real.sq_sqrt (by positivity)
  have rp : 0 ≤ r := (movingRadius s).2
  have yp : 0 ≤ y := by dsimp [y,evenOrdinate]; positivity
  have jy := Nat.le_ceil (s/(4*Real.pi))
  have ju := Nat.ceil_lt_add_one (by positivity : 0 ≤ s/(4*Real.pi))
  have jy' := (div_le_iff₀ (by positivity : 0 < 4*Real.pi)).mp jy
  have ju' : (s/(4*Real.pi)+1)*(4*Real.pi) = s+4*Real.pi := by field_simp
  have ju2 := mul_lt_mul_of_pos_right ju (by positivity : 0 < 4*Real.pi)
  rw [ju'] at ju2
  have yl : s/2 ≤ y := by dsimp [y,evenOrdinate]; linarith only [jy']
  have yu : y ≤ 3/5*s := by dsimp [y,evenOrdinate]; linarith only [ju2,Real.pi_lt_four,hs]
  have su : r ≤ 6/5*s := by
    apply (sq_le_sq₀ rp (by positivity)).mp
    nlinarith only [rr,(sq_le_sq₀ yp (by positivity)).2 yu,sq_nonneg s]
  refine ⟨?_,su,?_⟩
  · apply (sq_le_sq₀ (by positivity) rp).mp
    rw [mul_pow,radius_sq]
    have s2 : (100:ℝ)^2 ≤ s^2 := (sq_le_sq₀ (by norm_num) sp.le).2 hs
    have p2 := (sq_le_sq₀ Real.pi_pos.le (by norm_num)).2 Real.pi_lt_four.le
    nlinarith only [rr,s2,p2,(sq_le_sq₀ (by positivity) yp).2 yl]
  · intro d
    let b := |1-2*(d:ℝ)| * Real.pi
    have b0 : 0 ≤ b := mul_nonneg (abs_nonneg _) Real.pi_pos.le
    have ps : ‖pole s d‖^2 = s^2+b^2 := by rw [pole_norm_sq]; simp [b,mul_pow]
    have oddGap : (1:ℤ) ≤ |(|1-2*d|) - 2*(J:ℤ)| := by
      rcases le_or_gt d 0 with e|e
      · rw [abs_of_nonneg (by omega : 0≤1-2*d)]
        exact Int.add_one_le_iff.mpr (abs_pos.mpr (by omega))
      · rw [abs_of_nonpos (by omega : 1-2*d≤0)]
        exact Int.add_one_le_iff.mpr (abs_pos.mpr (by omega))
    have oddGap' : (1:ℝ) ≤ |(|1-2*(d:ℝ)|) - 2*(J:ℝ)| := by exact_mod_cast oddGap
    have gap : Real.pi ≤ |b-y| := by
      have eq : b-y = (|1-2*(d:ℝ)| - 2*(J:ℝ))*Real.pi := by dsimp [b,y,evenOrdinate,J]; ring
      rw [eq,abs_mul,abs_of_pos Real.pi_pos]
      simpa using mul_le_mul_of_nonneg_right oddGap' Real.pi_pos.le
    have sqeq : |r-‖pole s d‖| * (r+‖pole s d‖) = |b-y| * (b+y) := by
      rw [←abs_of_nonneg (add_nonneg rp (norm_nonneg _)),←abs_mul,
        ←abs_of_nonneg (add_nonneg b0 yp),←abs_mul,show (r-‖pole s d‖)*(r+‖pole s d‖)=r^2-‖pole s d‖^2 by ring,
        show (b-y)*(b+y)=b^2-y^2 by ring,rr,ps]
      rw [show s^2+y^2-(s^2+b^2) = -(b^2-y^2) by ring,abs_neg]
    change 1/2 ≤ |r-‖pole s d‖|
    by_contra! bad
    have pp := (abs_lt.mp bad).1
    have small := mul_lt_mul_of_pos_right bad
      (show 0 < r+‖pole s d‖ from add_pos_of_nonneg_of_pos rp (norm_pos_iff.mpr (pole_ne_zero _ _)))
    have big := mul_le_mul gap (show s/2 ≤ b+y by linarith) (by positivity) (abs_nonneg _)
    nlinarith only [sqeq,small,big,su,hs,pp,
      mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) sp.le]

/-- Small denominator forces an actual pole close to z by taking a logarithm
near 1. This provides a bound independent of the imaginary frequency. -/
theorem pole_denominator_clear {s : ℝ} {z : ℂ} (avoid : ∀ d, 1/2 ≤ ‖z-pole s d‖) :
    1/3 ≤ ‖1+Complex.exp (z-s)‖ := by
  let v : ℂ := -(1+Complex.exp (z-s))
  have ve : 1+v = -Complex.exp (z-s) := by dsimp [v]; ring
  have nz : 1+v ≠ 0 := by rw [ve]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)
  by_contra! bad
  have vsmall : ‖v‖ < 1/3 := by simpa only [v,norm_neg] using bad
  have logsmall := Complex.norm_log_one_add_half_le_self (show ‖v‖ ≤ 1/2 by linarith)
  let w := Complex.log (1+v)
  have poleHit : 1+Complex.exp ((z-w)-s)=0 := by
    rw [show (z-w)-s=(z-s)-w by ring,Complex.exp_sub,show Complex.exp w = _ from Complex.exp_log nz,
      ve,div_neg,div_self (Complex.exp_ne_zero _)]
    ring
  obtain ⟨d,eq⟩ := (denominator_zero_iff s (z-w)).mp poleHit
  have contra := avoid d
  rw [←eq,sub_sub_cancel] at contra
  linarith only [contra,logsmall,vsmall]

theorem moving_circle_denominator {s : ℝ} (hs : 100 ≤ s) {z : ℂ} (hz : ‖z‖=movingRadius s) :
    1/3 ≤ ‖1+Complex.exp (z-s)‖ := by
  apply pole_denominator_clear
  intro d
  have h := (moving_radius_geometry hs).2.2 d
  rw [←hz] at h
  exact h.trans (abs_norm_sub_norm_le z (pole s d))

def interiorPoles (s : ℝ) (r : ℝ≥0) : Finset ℤ :=
  (Finset.Icc (-((⌈(r:ℝ)⌉₊+1:ℕ):ℤ)) ((⌈(r:ℝ)⌉₊+1:ℕ):ℤ)).filter (fun d => ‖pole s d‖ < r)

theorem mem_interiorPoles (s : ℝ) (r : ℝ≥0) (d : ℤ) :
    d ∈ interiorPoles s r ↔ ‖pole s d‖ < r := by
  classical
  rw [interiorPoles,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    have hi := (Complex.abs_im_le_norm (pole s d)).trans h.le
    have eq : (pole s d).im=(1-2*(d:ℝ))*Real.pi := by simp [pole]
    rw [eq,abs_mul,abs_of_pos Real.pi_pos] at hi
    have ha := (le_mul_of_one_le_right (abs_nonneg (1-2*(d:ℝ))) (by linarith [Real.pi_gt_three])).trans hi
    have hc := ha.trans (Nat.le_ceil (r:ℝ))
    refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,h⟩
    · exact_mod_cast (show -((⌈(r:ℝ)⌉₊:ℝ)+1) ≤ (d:ℝ) by linarith only [(abs_le.mp hc).2,abs_nonneg (1-2*(d:ℝ)),hc])
    · exact_mod_cast (show (d:ℝ) ≤ ((⌈(r:ℝ)⌉₊:ℝ)+1) by linarith only [(abs_le.mp hc).1,abs_nonneg (1-2*(d:ℝ)),hc])

/-- In the disk of the moving circle the short-cycle polynomial tends
uniformly to zero for every fixed k. -/
theorem small_polynomial_moving_circle (k : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ s : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ movingRadius s →
      ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ ε := by
  have lim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul ((k:ℝ)*2^k)
  have act := lim.eventually (gt_mem_nhds (by simpa using he))
  filter_upwards [act,eventually_ge_atTop (100:ℝ)] with s bound hs z hz
  have sp : 0 < s := by linarith
  have su := (moving_radius_geometry hs).2.1
  have sz : ‖z‖ ≤ 2*s := hz.trans (by linarith)
  have z1 : 1 ≤ 2*s := by linarith
  let term (j : ℕ) := if j=0 then (0:ℂ) else (cycleKernel j s : ℂ)*z^j/(j.factorial:ℂ)
  have eq : ((truncatedCycles k s).map Complex.ofRealHom).eval z = ∑ j ∈ Finset.range k, term j := by
    simp only [truncatedCycles,Polynomial.map_sum,Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases a : j=0 <;> simp [term,a,Polynomial.eval_monomial,div_mul_eq_mul_div]
  rw [eq]
  apply (norm_sum_le ..).trans
  have b (j : ℕ) (hj : j ∈ Finset.range k) : ‖term j‖ ≤ Real.exp (-s)*(2*s)^k := by
    by_cases a : j=0
    · simp [term,a]; positivity
    have pj := cycleKernel_factorial_bound sp.le j (by omega)
    have fac : 0 < (j.factorial:ℝ) := by positivity
    simp only [term,if_neg a,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_natCast]
    rw [div_le_iff₀ fac]
    have zup := (pow_le_pow_left₀ (norm_nonneg z) sz j).trans
      (pow_le_pow_right₀ z1 (Finset.mem_range.mp hj).le)
    nlinarith only [mul_le_mul pj zup (pow_nonneg (norm_nonneg z) _) (by positivity)]
  have sum := Finset.sum_le_sum b
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  apply sum.trans
  change (k:ℝ)*2^k*(s^k*Real.exp (-s))<ε at bound
  rw [mul_pow]
  linarith

/-- A small short-cycle polynomial gives a degree-independent Cauchy
constant on the explicit moving contour. -/
theorem moving_cauchy_of_small {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 100≤s)
    (small : ∀ z : ℂ, ‖z‖ ≤ movingRadius s →
      ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ Real.log 2) (m : ℕ) :
    ‖(angularValue m k s : ℂ) -
      ∑ d ∈ interiorPoles s (movingRadius s),
        poleAmplitude k s d * ((‖pole s 0‖:ℂ)/pole s d)^m‖ ≤ 12*(10/11)^m := by
  obtain ⟨wide,_,clear⟩ := moving_radius_geometry hs
  have rp : 0 < (movingRadius s:ℝ) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr (pole_ne_zero s 0))) wide
  have raw := angular_finite_pole_cauchy hk s (interiorPoles s (movingRadius s)) (movingRadius s)
    (show 0 < movingRadius s from rp) (mem_interiorPoles s (movingRadius s))
    (fun d e => by have h := clear d; rw [e,sub_self,abs_zero] at h; norm_num at h) (M:=12) (by
      intro z hz
      let P := ((truncatedCycles k s).map Complex.ofRealHom).eval z
      have pm : ‖P‖ ≤ Real.log 2 := small z hz.le
      have bounded : ‖Complex.exp (-P)‖ ≤ 2 := by
        apply (Complex.norm_exp_le_exp_norm _).trans
        rw [norm_neg,←Real.exp_log (by norm_num : (0:ℝ)<2)]
        gcongr
      have sz : 0 ≤ s := by linarith
      have rexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr sz)
      have bb := moving_circle_denominator hs hz
      change ‖(1+(Real.exp (-s):ℂ))*Complex.exp (-P)/(1+Complex.exp (z-s))‖ ≤ _
      rw [norm_div,norm_mul,div_le_iff₀ (by linarith)]
      have coeff : ‖(1+(Real.exp (-s):ℂ))‖ ≤ 2 := by
        rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        linarith
      nlinarith only [bb,mul_le_mul coeff bounded (norm_nonneg _) (by norm_num)]) m
  apply raw.trans
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) rp.le) _ m) (by norm_num)
  rw [div_le_iff₀ rp]
  linarith only [wide]

/-- A degree-independent bound for the actual residue truncation on moving
circles. The degree and coordinate can be chosen simultaneously. -/
theorem fixed_cutoff_moving_cauchy {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ s : ℝ in atTop, ∀ m : ℕ,
      ‖(angularValue m k s : ℂ) -
        ∑ d ∈ interiorPoles s (movingRadius s),
          poleAmplitude k s d * ((‖pole s 0‖:ℂ)/pole s d)^m‖ ≤ 12*(10/11)^m := by
  have hp := small_polynomial_moving_circle k (Real.log_pos (by norm_num : (1:ℝ)<2))
  filter_upwards [hp,eventually_ge_atTop (100:ℝ)] with s small hs m
  exact moving_cauchy_of_small hk hs small m

end LongCycle
