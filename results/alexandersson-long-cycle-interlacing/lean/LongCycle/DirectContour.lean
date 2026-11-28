import LongCycle.AllCircle
import LongCycle.RetainedPairErrors

noncomputable section
namespace LongCycle
open Real Complex
open scoped NNReal BigOperators

def contourResidual (n k : ℕ) (s : ℝ) (r : ℝ≥0) : ℂ :=
  (angularValue n k s : ℂ)-∑ d ∈ interiorPoles s r, poleResidueTerm n k s d

def contourErrorBound (s M : ℝ) (n : ℕ) : ℝ :=
  11*‖pole s 0‖^2/Real.pi*Real.exp (2*M)*(10/11:ℝ)^n

/-- Given any bound for the actual polynomial on the disk, one admissible
radius controls both scaled Cauchy errors at all degrees. -/
theorem direct_contour_errors {k : ℕ} (hk : 2≤k) {s M : ℝ} (hs : 0≤s)
    (disk : ∀ z : ℂ, ‖z‖ ≤ (6/5)*‖pole s 0‖ →
      ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ M) :
    ∃ r : ℝ≥0, (11/10)*‖pole s 0‖ ≤ (r:ℝ) ∧ (r:ℝ)≤(6/5)*‖pole s 0‖ ∧
      (∀ d : ℤ, 1/5≤|(r:ℝ)-‖pole s d‖|) ∧
      ∀ n : ℕ, let H := 2*‖poleAmplitude k s 0‖
        let θ := principalAngle s
        ‖contourResidual n k s r‖ ≤ H*contourErrorBound s M n ∧
        ‖contourResidual (n+1) k s r-(Real.cos θ:ℂ)*contourResidual n k s r‖ ≤
          H*Real.sin θ*contourErrorBound s M n := by
  let R := ‖pole s 0‖
  let C := ‖1+(Real.exp (-s):ℂ)‖
  let P := ((truncatedCycles k s).map Complex.ofRealHom).eval (pole s 0)
  let H := 2*‖poleAmplitude k s 0‖
  let θ := principalAngle s
  have Rp : 0<R := norm_pos_iff.mpr (pole_ne_zero _ _)
  obtain ⟨r,wide,small,clear⟩ := circle_with_clearance s
  have rp : (0:ℝ)<r := (mul_pos (by norm_num) Rp).trans_le wide
  have q : R/(r:ℝ) ≤ 10/11 := (div_le_iff₀ rp).mpr (by change 11/10*R ≤ _ at wide; linarith only [wide])
  have Cp : 0≤C := norm_nonneg _
  have raw (n : ℕ) : ‖contourResidual n k s r‖ ≤ (11*C*Real.exp M)*(10/11:ℝ)^n := by
    have cg := angular_finite_pole_cauchy hk s (interiorPoles s r) r (show 0<r from rp)
      (mem_interiorPoles s r) (fun d e => by have h := clear d; rw [e,sub_self,abs_zero] at h;norm_num at h)
      (M:=11*C*Real.exp M) (by
        intro z hz
        let p := ((truncatedCycles k s).map Complex.ofRealHom).eval z
        have pM : ‖p‖≤M := disk z (hz.le.trans small)
        have pe : ‖Complex.exp (-p)‖ ≤ Real.exp M :=
          (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ((norm_neg _).le.trans pM))
        have den := uniform_circle_denominator (s:=s) (z:=z) (fun d =>
          (show 1/5≤|‖z‖-‖pole s d‖| by rw [hz];exact clear d).trans (abs_norm_sub_norm_le z _))
        change ‖(1+(Real.exp (-s):ℂ))*Complex.exp (-p)/(1+Complex.exp (z-s))‖≤_
        rw [norm_div,norm_mul,div_le_iff₀ (by linarith)]
        change C*‖Complex.exp (-p)‖ ≤ _
        have b := mul_le_mul_of_nonneg_left den (show 0≤11*C*Real.exp M by positivity)
        nlinarith only [b,mul_le_mul_of_nonneg_left pe Cp]) n
    exact cg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg Rp.le rp.le) q n) (by positivity))
  have back : P.re ≤ M := (Complex.re_le_norm P).trans
    (disk (pole s 0) (by change R≤6/5*R;linarith))
  have hH : H = 2*(C*Real.exp (-P.re)/R) := by
    simp only [H,poleAmplitude,norm_div,norm_mul,Complex.norm_exp,Complex.neg_re,C,P,R]
  have sinθ : Real.sin θ = Real.pi/R := by
    have h := Complex.norm_mul_sin_arg (pole s 0)
    rw [←principalAngle_arg hs] at h
    have im : (pole s 0).im=Real.pi := by simp [pole]
    rw [im] at h
    have eq : R*Real.sin θ=Real.pi := h
    apply (eq_div_iff Rp.ne').mpr
    linarith only [eq]
  have ep : Real.exp M ≤ Real.exp (-P.re)*Real.exp (2*M) := by
    rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [back])
  refine ⟨r,wide,small,clear,?_⟩
  intro n
  let B := (11*C*Real.exp M)*(10/11:ℝ)^n
  have normalized : 2*B ≤ H*Real.sin θ*contourErrorBound s M n := by
    rw [hH,sinθ,contourErrorBound]
    change 2*B ≤ 2*(C*Real.exp (-P.re)/R)*(Real.pi/R)*(11*R^2/Real.pi*Real.exp (2*M)*(10/11:ℝ)^n)
    calc
      _ ≤ (2*11*C*(10/11:ℝ)^n)*(Real.exp (-P.re)*Real.exp (2*M)) := by
        have h := mul_le_mul_of_nonneg_left ep (show 0≤2*11*C*(10/11:ℝ)^n by positivity)
        dsimp [B]
        linarith only [h]
      _ = _ := by field_simp [Rp.ne',Real.pi_ne_zero]
  have b : 0≤B := by dsimp [B]; positivity
  have cc : ‖(Real.cos θ:ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using Real.abs_cos_le_one θ
  have Hn : 0≤H := mul_nonneg (by norm_num) (norm_nonneg _)
  have up : H*Real.sin θ*contourErrorBound s M n ≤ H*contourErrorBound s M n :=
    mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one θ) Hn) (by unfold contourErrorBound;positivity)
  constructor
  · exact (raw n).trans ((by linarith : B≤2*B).trans (normalized.trans up))
  · have next := raw (n+1)
    rw [pow_succ] at next
    have nn : ‖contourResidual (n+1) k s r‖ ≤ B := by change ‖_‖≤B; dsimp [B]; nlinarith only [next,b]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have h := mul_le_mul cc (raw n) (norm_nonneg _) (by norm_num)
    linarith only [nn,h,normalized]

end LongCycle
