import LongCycle.UniformContour
import LongCycle.PhaseAssembly

noncomputable section
namespace LongCycle
open Complex Filter Polynomial
open scoped Topology BigOperators NNReal

private def separatingRadius (s : ℝ) := (‖pole s 0‖+‖pole s (-1)‖)/2

private theorem continuous_pole (d : ℤ) : Continuous (fun s => pole s d) := by
  unfold pole; fun_prop

private theorem continuous_radius : Continuous separatingRadius :=
  ((continuous_pole 0).norm.add (continuous_pole (-1)).norm).div_const 2

private theorem separating_radius_bounds (s : ℝ) :
    ‖pole s 0‖ < separatingRadius s ∧ separatingRadius s < ‖pole s (-1)‖ := by
  dsimp [separatingRadius]
  constructor <;> linarith only [principal_distance_lt s]

private theorem radius_free (s : ℝ) (d : ℤ) : ‖pole s d‖ ≠ separatingRadius s := by
  obtain ⟨h₁,h₂⟩ := separating_radius_bounds s
  by_cases d0 : d=0
  · subst d; exact h₁.ne
  by_cases d1 : d=1
  · subst d; simpa only [pole_conjugate, norm_conj] using h₁.ne
  exact (h₂.trans_le (nonprincipal_distance s d0 d1)).ne'

private theorem truncated_continuous {α : Type*} [TopologicalSpace α] (k : ℕ)
    {s : α → ℝ} {z : α → ℂ} (hs : Continuous s) (hz : Continuous z) :
    Continuous (fun x => (((truncatedCycles k (s x)).map Complex.ofRealHom).eval (z x))) := by
  simp only [truncatedCycles,Polynomial.map_sum,eval_finset_sum]
  apply continuous_finset_sum
  intro j _
  by_cases hj : j=0
  · simp only [hj,if_true,Polynomial.map_zero,eval_zero]
    exact continuous_const
  · simp only [if_neg hj,Polynomial.map_monomial,eval_monomial,Complex.ofRealHom_eq_coe]
    have cont : Continuous (cycleKernel j) := continuous_iff_continuousAt.mpr fun x =>
      (cycleKernel_deriv (Nat.pos_of_ne_zero hj) x).continuousAt
    exact (Complex.continuous_ofReal.comp ((cont.comp hs).div_const _)).mul (hz.pow _)

private theorem amplitude_continuous (k : ℕ) (d : ℤ) : Continuous (fun s => poleAmplitude k s d) := by
  unfold poleAmplitude
  have hp := truncated_continuous k continuous_id (continuous_pole d)
  apply Continuous.div _ (continuous_pole d) (fun s => pole_ne_zero s d)
  apply Continuous.mul _ (Complex.continuous_exp.comp hp.neg)
  fun_prop

private theorem generator_continuousOn {α : Type*} [TopologicalSpace α] (k : ℕ) {U : Set α}
    {s : α → ℝ} {z : α → ℂ} (hs : Continuous s) (hz : Continuous z)
    (free : ∀ x ∈ U, 1+Complex.exp (z x-s x) ≠ 0) :
    ContinuousOn (fun x => poleGenerator k (s x) (z x)) U := by
  unfold poleGenerator
  have p := truncated_continuous k hs hz
  apply ContinuousOn.div _ _ free
  · apply Continuous.continuousOn
    apply Continuous.mul _ (Complex.continuous_exp.comp p.neg)
    fun_prop
  · fun_prop

/-- A single geometric bound controls all coordinates in a prescribed compact
interval, with the same constant and the same contraction for every degree. -/
theorem compact_principal_error {k : ℕ} (hk : 2 ≤ k) {S : ℝ} (hS : 0 ≤ S) :
    ∃ M q : ℝ, 0 < M ∧ 0 ≤ q ∧ q < 1 ∧ ∀ s ∈ Set.Icc 0 S, ∀ n : ℕ,
      ‖(angularValue n k s:ℂ) - principalContribution n (k-1) s‖ ≤ M*q^n := by
  let I := Set.Icc (0:ℝ) S
  let K := I ×ˢ Metric.sphere (0:ℂ) 1
  let z : ℝ × ℂ → ℂ := fun x => (separatingRadius x.1:ℂ) * x.2
  have zc : Continuous z := (Complex.continuous_ofReal.comp (continuous_radius.comp continuous_fst)).mul continuous_snd
  have pos (s : ℝ) : 0 < separatingRadius s := (norm_nonneg _).trans_lt (separating_radius_bounds s).1
  have free (x : ℝ × ℂ) (hx : x ∈ K) : 1+Complex.exp (z x - x.1) ≠ 0 := by
    have hu : ‖x.2‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hx.2
    have eqn : ‖z x‖=separatingRadius x.1 := by simp [z,hu,abs_of_pos (pos x.1)]
    intro bad
    obtain ⟨d,hd⟩ := (denominator_zero_iff _ _).mp bad
    exact radius_free x.1 d (hd ▸ eqn)
  have cont := (generator_continuousOn k continuous_fst zc free).norm
  have comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere ..)
  obtain ⟨M,hM⟩ := comp.bddAbove_image cont
  let q := fun s => ‖pole s 0‖/separatingRadius s
  have qc : Continuous q := (continuous_pole 0).norm.div continuous_radius (fun s => (pos s).ne')
  obtain ⟨sM,hm,mx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hS) qc.continuousOn
  have qlo (s : ℝ) : 0 ≤ q s := div_nonneg (norm_nonneg _) (pos _).le
  refine ⟨max 1 M,q sM,lt_of_lt_of_le zero_lt_one (le_max_left _ _),qlo _,?_,?_⟩
  · exact (div_lt_one (pos _)).mpr (separating_radius_bounds _).1
  · intro s hs n
    let r : ℝ≥0 := ⟨separatingRadius s,(pos s).le⟩
    have hD (d : ℤ) : d ∈ ({0,1}:Finset ℤ) ↔ ‖pole s d‖ < r := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact (separating_radius_bounds s).1
        · simpa only [pole_conjugate,norm_conj] using (separating_radius_bounds s).1
      · by_contra! bad
        exact ((separating_radius_bounds s).2.trans_le (nonprincipal_distance s bad.2.1 bad.2.2)).not_gt bad.1
    have bd (y : ℂ) (hy : ‖y‖=r) : ‖poleGenerator k s y‖ ≤ max 1 M := by
      let v := y/(separatingRadius s:ℂ)
      have hv : ‖v‖=1 := by simp [v,hy,r,abs_of_pos (pos s),(pos s).ne']
      have mem : (s,v) ∈ K := ⟨hs,by simpa [Metric.mem_sphere,dist_zero_right] using hv⟩
      have yz : z (s,v) = y := by dsimp [z,v]; field_simp [show (separatingRadius s:ℂ) ≠ 0 by exact_mod_cast (pos s).ne']
      have t := hM (Set.mem_image_of_mem (fun x : ℝ × ℂ => ‖poleGenerator k x.1 (z x)‖) mem)
      change ‖poleGenerator k s (z (s,v))‖ ≤ M at t
      rw [yz] at t
      exact t.trans (le_max_right _ _)
    have raw := angular_finite_pole_cauchy hk s {0,1} r (pos s) hD (radius_free s) bd n
    have swap : k-1+1=k := by omega
    simp only [Finset.sum_insert (by decide : (0:ℤ) ∉ ({1}:Finset ℤ)),Finset.sum_singleton] at raw
    change _ ≤ max 1 M * q s ^ n at raw
    rw [principalContribution,swap]
    exact raw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (qlo s) (mx hs) n) (le_trans zero_le_one (le_max_left _ _)))

/-- Both value and consecutive-degree angular comparisons hold simultaneously
throughout each fixed compact interval of coordinates for all sufficiently
large degrees. The bound is uniform in the coordinate. -/
theorem middle_comparison_compact {m : ℕ} (hm : 1≤m) {S : ℝ} (hS : 0≤S) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 S,
      let H := 2*‖poleAmplitude (m+1) s 0‖
      let θ := principalAngle s
      |angularValue n (m+1) s/H-Real.cos (principalPhase n m s)| < 1/2 ∧
      |(angularValue (n+1) (m+1) s-Real.cos θ*angularValue n (m+1) s)/(H*Real.sin θ)
          +Real.sin (principalPhase n m s)| < 1/2 := by
  let H := fun s => 2*‖poleAmplitude (m+1) s 0‖
  let D := fun s => H s*Real.sin (principalAngle s)
  have hH (s : ℝ) : 0<H s := mul_pos (by norm_num) (norm_pos_iff.mpr (poleAmplitude_ne_zero _ _ _))
  have dp (s : ℝ) : 0<D s := mul_pos (hH s) (sin_principalAngle_pos s)
  have Dc : Continuous D := by
    exact (continuous_const.mul (amplitude_continuous (m+1) 0).norm).mul
      (Real.continuous_sin.comp (continuous_iff_continuousAt.mpr fun s => (principalAngle_deriv s).continuousAt))
  obtain ⟨a,_,amin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hS) Dc.continuousOn
  obtain ⟨M,q,_,hq0,hq1,bound⟩ := compact_principal_error (k:=m+1) (by omega) hS
  have hz : Tendsto (fun n : ℕ => M*q^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul M
  have small := hz.eventually_lt_const (show 0 < D a/4 by linarith [dp a])
  filter_upwards [small,(tendsto_add_atTop_nat 1).eventually small] with n hn hn' s hs
  let e := fun i => angularValue i (m+1) s-H s*Real.cos (principalPhase i m s)
  have err (i : ℕ) : |e i|≤M*q^i := by
    have f := bound s hs i
    rw [Nat.add_sub_cancel,principalContribution_cos _ _ _ hs.1,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] at f
    exact f
  have en := (err n).trans_lt hn
  have en' := (err (n+1)).trans_lt hn'
  have minD : D a ≤ D s := amin hs
  have dH : D s ≤ H s := by
    simpa [D] using mul_le_mul_of_nonneg_left (Real.sin_le_one (principalAngle s)) (hH s).le
  constructor
  · change |angularValue n (m+1) s/H s-Real.cos (principalPhase n m s)|<1/2
    rw [show angularValue n (m+1) s/H s-Real.cos (principalPhase n m s)=e n/H s by
      dsimp [e]; field_simp [(hH s).ne']]
    rw [abs_div,abs_of_pos (hH s),div_lt_iff₀ (hH s)]
    linarith only [en,minD,dH,hH s]
  · let θ := principalAngle s
    have shift : principalPhase (n+1) m s=principalPhase n m s+θ := by
      dsimp [principalPhase,θ]; push_cast; ring
    change |(angularValue (n+1) (m+1) s-Real.cos θ*angularValue n (m+1) s)/(D s)
      +Real.sin (principalPhase n m s)|<1/2
    rw [show (angularValue (n+1) (m+1) s-Real.cos θ*angularValue n (m+1) s)/(D s)
      +Real.sin (principalPhase n m s)=(e (n+1)-Real.cos θ*e n)/(D s) by
      dsimp only [e]; rw [shift,Real.cos_add]; field_simp [(dp s).ne']; dsimp only [D,θ]; ring]
    rw [abs_div,abs_of_pos (dp s),div_lt_iff₀ (dp s)]
    have triangle := abs_sub (e (n+1)) (Real.cos θ*e n)
    rw [abs_mul] at triangle
    have cosb : |Real.cos θ| * |e n| ≤ |e n| := by
      simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg (e n))
    linarith

end LongCycle
