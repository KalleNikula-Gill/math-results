import LongCycle.RemovedPoles

noncomputable section
namespace LongCycle
open Complex Filter
open scoped Topology

theorem geometricPart_deriv (p H : ℂ) (n : ℕ) {z : ℂ} (hz : z≠p) :
    iteratedDeriv n (geometricPart p H) z =
      H*p*(n.factorial:ℂ)/(p-z)^(n+1) := by
  induction n generalizing z with
  | zero => simp [geometricPart]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have eq : iteratedDeriv n (geometricPart p H) =ᶠ[𝓝 z]
        fun w => H*p*(n.factorial:ℂ)/(p-w)^(n+1) :=
      Filter.mem_of_superset (isOpen_ne.mem_nhds hz) fun w hw => ih hw
    rw [eq.deriv_eq]
    have hpow := (((hasDerivAt_const z p).sub (hasDerivAt_id z)).pow (n+1))
    have hd := ((hasDerivAt_const z (H*p*(n.factorial:ℂ))).div hpow
      (pow_ne_zero _ (sub_ne_zero.mpr hz.symm))).deriv
    change deriv (fun w => H*p*(n.factorial:ℂ)/(p-w)^(n+1)) z =
      (0*(p-z)^(n+1)-H*p*(n.factorial:ℂ)*((n+1:ℕ)*(p-z)^(n+1-1)*(0-1)))/((p-z)^(n+1))^2 at hd
    rw [hd]
    simp only [zero_mul,zero_sub,Nat.add_sub_cancel,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [sub_ne_zero.mpr hz.symm]
    ring

theorem middleRemainder_coeff (k n : ℕ) (hk : 2≤k) (s : ℝ) :
    iteratedDeriv n (middleRemainder k s).value 0 / (n.factorial:ℂ) =
      (scaledValue n k s : ℂ)/(n.factorial:ℂ) -
      poleAmplitude k s 0/(pole s 0)^n - poleAmplitude k s 1/(pole s 1)^n := by
  let B := poleGenerator k s
  let T (d : ℤ) := geometricPart (pole s d) (poleAmplitude k s d)
  have eq : (middleRemainder k s).value =ᶠ[𝓝 (0:ℂ)] B-T 0-T 1 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (norm_pos_iff.mpr (pole_ne_zero s 0))] with w hw
    exact middleRemainder_value k s (by simpa using hw)
  have cb : ContDiffAt ℂ n B 0 := by
    have hd : DifferentiableOn ℂ B {z : ℂ | 1+Complex.exp (z-s)≠0} :=
      fun _ hz => (poleGenerator_holomorphic hz).differentiableWithinAt
    have hop : IsOpen {z : ℂ | 1+Complex.exp (z-s)≠0} := isOpen_ne_fun (by fun_prop) continuous_const
    apply (hd.analyticOnNhd hop _ _).contDiffAt
    intro bad
    obtain ⟨d,h⟩ := (denominator_zero_iff s 0).mp bad
    exact pole_ne_zero s d h.symm
  have ct (d : ℤ) : ContDiffAt ℂ n (T d) 0 := by
    unfold T geometricPart
    fun_prop (disch := simpa using pole_ne_zero s d)
  have hd := complex_generator_deriv k s n 0
  rw [exponentialGenerator_coeff _ _ hk] at hd
  simp only [Complex.ofReal_zero] at hd
  have cb0 : ContDiffAt ℂ n (B-T 0) 0 := cb.sub (ct 0)
  rw [eq.iteratedDeriv_eq n,iteratedDeriv_sub cb0 (ct 1),
    iteratedDeriv_sub cb (ct 0)]
  change (iteratedDeriv n (poleGenerator k s) 0-
    iteratedDeriv n (geometricPart (pole s 0) (poleAmplitude k s 0)) 0-
    iteratedDeriv n (geometricPart (pole s 1) (poleAmplitude k s 1)) 0)/_ = _
  rw [hd,geometricPart_deriv _ _ _ (pole_ne_zero s 0).symm,geometricPart_deriv _ _ _ (pole_ne_zero s 1).symm]
  have nf : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [sub_zero,pow_succ]
  field_simp [nf,pole_ne_zero]

/-- After removing the nearest pair, the Taylor series of the actual permutation
enumerators extends throughout the disk bounded by the next pair. -/
theorem middleRemainder_hasSum (k : ℕ) (hk : 2≤k) (s : ℝ) {z : ℂ}
    (hz : ‖z‖<‖pole s (-1)‖) :
    HasSum (fun n : ℕ => ((scaledValue n k s : ℂ)/(n.factorial:ℂ) -
      poleAmplitude k s 0/(pole s 0)^n - poleAmplitude k s 1/(pole s 1)^n)*z^n)
      ((middleRemainder k s).value z) := by
  apply (Complex.hasSum_taylorSeries_on_ball (middleRemainder_regular k s)
    (by simpa using hz : z∈Metric.ball 0 ‖pole s (-1)‖)).congr_fun
  intro n
  rw [←middleRemainder_coeff k n hk s]
  simp [div_eq_mul_inv]; ring

/-- Exponentially weighted principal-pair error tends to zero at each fixed
parameter. The available ratio is the distance to the next pair of poles. -/
theorem principal_error_decay (k : ℕ) (hk : 2≤k) (s a : ℝ) (ha : 0≤a)
    (hr : a*‖pole s 0‖<‖pole s (-1)‖) :
    Tendsto (fun n : ℕ => (a:ℂ)^n *
      (((‖pole s 0‖:ℂ)^n*(scaledValue n k s:ℂ)/(n.factorial:ℂ))-
        principalContribution n (k-1) s)) atTop (𝓝 0) := by
  let R := ‖pole s 0‖
  have h := (middleRemainder_hasSum k hk s
    (z:=((a*R:ℝ):ℂ)) (by simpa [abs_of_nonneg ha,R] using hr)).summable.tendsto_atTop_zero
  apply h.congr'
  filter_upwards [] with n
  simp only [principalContribution,Nat.sub_add_cancel (show 1≤k by omega),Complex.ofReal_mul,
    mul_pow,div_eq_mul_inv,R]
  ring

end LongCycle
