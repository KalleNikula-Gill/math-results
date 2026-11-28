import LongCycle.Convergence
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

noncomputable section
namespace LongCycle
open Complex Real
open scoped BigOperators UpperHalfPlane

/-- Odd poles, enumerated by the bijection d ↦ 1−2d from ℤ to the odd integers. -/
def pole (s : ℝ) (d : ℤ) : ℂ := (s:ℂ)+(1-2*(d:ℂ))*Real.pi*I

/-- The Fourier expansion of the normalized single-cycle enumerator, specialized
at t = −exp(−s) and viewed in the complex numbers. -/
theorem single_fourier {s : ℝ} (hs : 0<s) (m : ℕ) (hm : 1≤m) :
    HasSum (fun u : ℕ => (u:ℂ)^m*(-(Real.exp (-s):ℂ))^u)
      (scaledValue (m+1) (m+1) s:ℂ) := by
  have ht : ‖-Real.exp (-s)‖<1 := by
    rw [norm_neg,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_lt_one_iff]; linarith
  have h := Series.expansion_hasSum (n:=m+1) (k:=m+1) (by omega) ht
  simp only [Series.single_coeff (m+1) (by omega),Nat.add_sub_cancel,Int.cast_pow,
    Int.cast_natCast] at h
  simpa [scaledValue] using Complex.hasSum_ofReal.mpr h

/-- Lipschitz summation gives the actual pole expansion of C_{m+1}/(1−t)^{m+1}. -/
theorem single_poles_pos {s : ℝ} (hs : 0<s) (m : ℕ) (hm : 1≤m) :
    (scaledValue (m+1) (m+1) s:ℂ) =
      (m.factorial:ℂ)*∑' d : ℤ, 1/(pole s d)^(m+1) := by
  let z : UpperHalfPlane := ⟨⟨-1/2,s/(2*Real.pi)⟩,div_pos hs (by positivity)⟩
  let A : ℂ := -2*Real.pi*I
  have An : A≠0 := by simp [A,Real.pi_ne_zero]
  have zre : z.re = -1/2 := rfl
  have zim : z.im = s/(2*Real.pi) := rfl
  have hz : 2*(Real.pi:ℂ)*I*(z:ℂ) = -(s:ℂ) + -(Real.pi:ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,zre,zim] <;> field_simp
  have he : Complex.exp (2*(Real.pi:ℂ)*I*(z:ℂ)) = -(Real.exp (-s):ℂ) := by
    rw [hz,Complex.exp_add,neg_mul,Complex.exp_neg ((Real.pi:ℂ)*I),Complex.exp_pi_mul_I]
    simp [Complex.ofReal_exp]
  have hterm (d : ℤ) : 1/(pole s d)^(m+1) =
      (A^(m+1))⁻¹ * (1/((z:ℂ)+(d:ℂ))^(m+1)) := by
    have hd : pole s d=A*((z:ℂ)+(d:ℂ)) := by
      dsimp [A,pole]
      linear_combination hz
    rw [hd,mul_pow]; simp [one_div,mul_comm]
  have eq := EisensteinSeries.qExpansion_identity hm z
  rw [he,(single_fourier hs m hm).tsum_eq] at eq
  simp_rw [hterm]
  rw [tsum_mul_left,eq]
  change _ = (m.factorial:ℂ)*((A^(m+1))⁻¹*(A^(m+1)/(m.factorial:ℂ)*_))
  field_simp [An,Nat.factorial_ne_zero]


def poleMajorant (j : ℕ) (d : ℤ) : ℝ :=
  ((2*Real.pi)^j)⁻¹*(1/|(d:ℝ)+(-1/2)|^j)

theorem pole_im_abs (s : ℝ) (d : ℤ) :
    |(pole s d).im| = (2*Real.pi)*|(d:ℝ)+(-1/2)| := by
  have hi : (pole s d).im=-(2*Real.pi)*((d:ℝ)+(-1/2)) := by simp [pole]; ring
  rw [hi,abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]

theorem shifted_integer_ne (d : ℤ) : (d:ℝ)+(-1/2)≠0 := by
  intro h
  have eq : (2:ℝ)*(d:ℝ)=1 := by linarith
  have e : (2:ℤ)*d=1 := by exact_mod_cast eq
  omega

theorem pole_ne_zero (s : ℝ) (d : ℤ) : pole s d ≠ 0 := by
  intro h
  have hi := pole_im_abs s d
  rw [h] at hi
  simp [Real.pi_ne_zero,shifted_integer_ne] at hi

theorem poleMajorant_summable (j : ℕ) (hj : 1<j) : Summable (poleMajorant j) := by
  have h := (Real.summable_one_div_int_add_rpow (-1/2) (j:ℝ)).mpr (by exact_mod_cast hj)
  change Summable (fun d : ℤ => ((2*Real.pi)^j)⁻¹*(1/|(d:ℝ)+(-1/2)|^j))
  simpa using h.mul_left (((2*Real.pi)^j)⁻¹)

theorem pole_term_bound (s : ℝ) (j : ℕ) (d : ℤ) :
    ‖1/(pole s d)^j‖ ≤ poleMajorant j d := by
  have h := Complex.abs_im_le_norm (pole s d)
  rw [pole_im_abs] at h
  have pos := mul_pos (by positivity : (0:ℝ)<2*Real.pi) (abs_pos.mpr (shifted_integer_ne d))
  calc
    _ = 1/‖pole s d‖^j := by simp
    _ ≤ 1/((2*Real.pi)*|(d:ℝ)+(-1/2)|)^j :=
      one_div_le_one_div_of_le (pow_pos pos j) (pow_le_pow_left₀ pos.le h j)
    _ = _ := by rw [mul_pow]; simp [poleMajorant,one_div,mul_comm]

theorem pole_sum_continuous (j : ℕ) (hj : 1<j) :
    Continuous fun s : ℝ => ∑' d : ℤ, (1:ℂ)/(pole s d)^j := by
  apply continuous_tsum (u:=poleMajorant j) _ (poleMajorant_summable j hj) (fun d s => pole_term_bound s j d)
  intro d
  apply continuous_const.div
  · unfold pole; fun_prop
  · exact fun s => pow_ne_zero _ (pole_ne_zero s d)

theorem scaled_continuous (n k : ℕ) : Continuous (scaledValue n k) := by
  apply Continuous.div
  · exact (realE n k).differentiable.continuous.comp (Real.continuous_exp.comp continuous_neg).neg
  · fun_prop
  · intro s; apply pow_ne_zero; rw [sub_neg_eq_add]; positivity

/-- The pole formula also holds at the reciprocal center s=0 by uniform
summable domination there. -/
theorem single_poles {s : ℝ} (hs : 0≤s) (m : ℕ) (hm : 1≤m) :
    (scaledValue (m+1) (m+1) s:ℂ) =
      (m.factorial:ℂ)*∑' d : ℤ, 1/(pole s d)^(m+1) := by
  have on : Set.EqOn (fun x : ℝ => (scaledValue (m+1) (m+1) x:ℂ))
      (fun x => (m.factorial:ℂ)*∑' d : ℤ, 1/(pole x d)^(m+1)) (Set.Ioi 0) :=
    fun _ hx => single_poles_pos hx m hm
  exact on.closure (Complex.continuous_ofReal.comp (scaled_continuous _ _))
    (continuous_const.mul (pole_sum_continuous _ (by omega))) (by rwa [closure_Ioi])

end LongCycle
