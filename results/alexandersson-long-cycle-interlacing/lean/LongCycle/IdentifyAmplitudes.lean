import LongCycle.TiltedCutoff
import LongCycle.UniformContour

noncomputable section
namespace LongCycle

open Complex Filter
open scoped BigOperators Topology

private theorem extract_pole_mode {ι : Type*} [DecidableEq ι] (D : Finset ι) (w a : ι → ℂ)
    (inj : Set.InjOn w D) {i : ι} (hi : i∈D) (m : ℕ) :
    let p := Lagrange.basis D w i
    (∑ j ∈ p.support, p.coeff j * ∑ d ∈ D, a d*w d^(m+j)) = a i*w i^m := by
  let p := Lagrange.basis D w i
  dsimp only
  change (∑ j ∈ p.support, p.coeff j * ∑ d ∈ D, a d*w d^(m+j)) = a i*w i^m
  calc
    _ = ∑ d ∈ D, a d*w d^m * p.eval (w d) := by
      simp only [Polynomial.eval_eq_sum,Polynomial.sum,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_add]; ring
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp [p,Lagrange.eval_basis_self inj hi]
      · intro d hd h
        rw [show p.eval (w d)=0 from Lagrange.eval_basis_of_ne h.symm hd,mul_zero]
      · simp [hi]

/-- Exponentially accurate consecutive coefficients determine every
amplitude strictly inside the comparison radius. The approximating
amplitudes need neither analytic continuation nor an a priori limit. -/
theorem finite_mode_identification {α ι : Type*} [DecidableEq ι] (F : Filter α) (D : Finset ι)
    (w H : ι → ℂ) (A : α → ι → ℂ) (inj : Set.InjOn w D) {t C : ℝ} (ht : 1≤t)
    (hC : 0≤C) (inside : ∀ i∈D, 1<t*‖w i‖) (m₀ : ℕ)
    (close : ∀ m≥m₀, ∀ᶠ x in F, ‖∑ d ∈ D,(A x d-H d)*w d^m‖ ≤ C/t^m)
    (i : ι) (hi : i∈D) : Tendsto (fun x => A x i) F (𝓝 (H i)) := by
  let p := Lagrange.basis D w i
  let K := ∑ j ∈ p.support, ‖p.coeff j‖
  have tp := zero_lt_one.trans_le ht
  have rad := inside i hi
  have wp : 0<‖w i‖ := by
    by_contra! hz
    have := mul_nonpos_of_nonneg_of_nonpos tp.le hz
    linarith
  have estimate (m : ℕ) (hm : m₀≤m) :
      ∀ᶠ x in F, ‖A x i-H i‖ ≤ (K*C)*((t*‖w i‖)⁻¹)^m := by
    have each : ∀ᶠ x in F, ∀ j∈p.support, ‖∑ d∈D,(A x d-H d)*w d^(m+j)‖ ≤ C/t^(m+j) :=
      (Filter.eventually_all_finset _).mpr fun j _ => close (m+j) (by omega)
    filter_upwards [each] with x h
    have step (j : ℕ) (hj : j∈p.support) :
        ‖p.coeff j*(∑ d∈D,(A x d-H d)*w d^(m+j))‖ ≤ ‖p.coeff j‖*(C/t^m) := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (h j hj).trans (div_le_div_of_nonneg_left hC (pow_pos tp _)
        (pow_le_pow_right₀ ht (by omega)))
    have coeff := (norm_sum_le p.support (fun j => p.coeff j*∑ d∈D,(A x d-H d)*w d^(m+j))).trans
      (Finset.sum_le_sum step)
    have eq := extract_pole_mode D w (fun j => A x j-H j) inj hi m
    change (∑ j∈p.support, p.coeff j*∑ d∈D,(A x d-H d)*w d^(m+j)) = (A x i-H i)*w i^m at eq
    rw [eq,norm_mul,norm_pow,←Finset.sum_mul] at coeff
    have small := (le_div_iff₀ (pow_pos wp m)).mpr coeff
    apply small.trans_eq
    dsimp only [K]
    rw [inv_pow,mul_pow]
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (mul_nonneg tp.le wp.le))
    ((inv_lt_one₀ (mul_pos tp wp)).2 rad)).const_mul (K*C)
  simp only [mul_zero] at lim
  have ev := (lim.eventually_lt_const hε).and (eventually_ge_atTop m₀)
  obtain ⟨m,hsmall,hm⟩ := ev.exists
  exact (estimate m hm).mono fun x hx => by simpa only [dist_eq_norm] using (hx.trans_lt hsmall)

/-- The real radius corresponding to the reciprocal complex normalizedPole. -/
def normalizedPole (s : ℝ) (d : ℤ) : ℂ := (‖pole s 0‖:ℂ)/pole s d

private theorem normalizedPole_norm (s : ℝ) (d : ℤ) : ‖normalizedPole s d‖=‖pole s 0‖/‖pole s d‖ := by
  simp [normalizedPole]

private theorem keep_iff {s t : ℝ} {i : ℤ} : 1<‖normalizedPole s i‖*t ↔ ‖pole s i‖<t*‖pole s 0‖ := by
  rw [normalizedPole_norm,div_mul_eq_mul_div,lt_div_iff₀ (norm_pos_iff.mpr (pole_ne_zero s i)),one_mul,mul_comm]

private theorem fixed_contour {k : ℕ} (hk : 3≤k) (s : ℝ) {t : ℝ} (ht : 1<t)
    (D : Finset ℤ) (hD : ∀ i : ℤ, i∈D ↔ 1<‖normalizedPole s i‖*t) :
    ∃ a C : ℝ, 1≤a ∧ a<t ∧ 0≤C ∧ (∀ i∈D,1<a*‖normalizedPole s i‖) ∧ ∀ m,
      ‖(angularValue m k s:ℂ) - ∑ i ∈ D, poleAmplitude k s i * normalizedPole s i^m‖ ≤ C/a^m := by
  let R := ‖pole s 0‖
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have members (i : ℤ) : i∈D ↔ ‖pole s i‖<t*R := (hD i).trans keep_iff
  have has0 : (0:ℤ)∈D := (members 0).2 (by change R<t*R; nlinarith only [mul_lt_mul_of_pos_right ht rp])
  obtain ⟨j,hj,mx⟩ := D.exists_max_image (fun i => ‖pole s i‖) ⟨0,has0⟩
  let r := (‖pole s j‖+t*R)/2
  have inner := (members j).1 hj
  have sep : ‖pole s j‖<r := by dsimp [r]; linarith only [inner]
  have rcap : r<t*R := by dsimp [r]; linarith only [inner]
  have rpos : 0<r := (norm_nonneg _).trans_lt sep
  have inR (d : ℤ) : d∈D ↔ ‖pole s d‖<r :=
    ⟨fun hd => (mx d hd).trans_lt sep,fun hd => (members d).2 (hd.trans rcap)⟩
  have free (d : ℤ) : ‖pole s d‖≠r := by
    intro e
    have md : d∈D := (members d).2 (e ▸ rcap)
    exact (inR d).1 md |>.ne e
  have cont : ContinuousOn (poleGenerator k s) (Metric.sphere (0:ℂ) r) := by
    intro z hz
    apply (poleGenerator_holomorphic _).continuousAt.continuousWithinAt
    rintro bad
    obtain ⟨d,e⟩ := (denominator_zero_iff s z).mp bad
    exact free d (e ▸ (by simpa using hz : ‖z‖ = r))
  obtain ⟨M,bound⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn cont
  let C := max M 0
  have cp : 0≤C := le_max_right _ _
  refine ⟨r/R,C,(one_le_div₀ rp).2 ((inR 0).1 has0).le,(div_lt_iff₀ rp).2 rcap,cp,?_,?_⟩
  · intro d hd
    rw [mul_comm,keep_iff]
    rwa [div_mul_cancel₀ _ rp.ne',←inR]
  · intro m
    have h := angular_finite_pole_cauchy (k:=k) (by omega) s D ⟨r,rpos.le⟩ rpos inR free
      (M:=C) (fun z hz => (bound z (by simpa using hz)).trans (le_max_left _ _)) m
    change _ ≤ C*(R/r)^m at h
    change _ ≤ C/(r/R)^m
    rw [show C/(r/R)^m=C*(R/r)^m by rw [div_eq_mul_inv,←inv_pow,inv_div]]
    exact h

private theorem product_coeff_joint {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s) (m : ℕ) :
    Tendsto (fun x : Finset ℤ × ℕ => PowerSeries.coeff m (poleProduct k s x.1))
      atTop (𝓝 (angularValue m k s:ℂ)) := by
  apply (poleProduct_coeff_tendsto hk hs m).comp
  apply tendsto_atTop.mpr
  intro S
  filter_upwards [eventually_ge_atTop ((S,0):Finset ℤ × ℕ)] with x hx
  exact hx.1

/-- The uniform multiplier in the finite tilted estimate, before t^(-n). -/
def tiltBudget (k : ℕ) (s V : ℝ) (S : Finset ℤ) (c : ℂ) : ℝ :=
  V*∑ i ∈ S, ‖normalizedPole s i‖^(k-1)*‖normalizedPole s i-c‖*
    Real.exp (V*∑ j ∈ S.erase i, ‖normalizedPole s j‖^k/‖1-normalizedPole s j/normalizedPole s i‖)

private theorem actual_tilt_eventually {k : ℕ} (hk : 3≤k) (s t V : ℝ) (ht : 1≤t)
    (var : ∀ N, (∑ v ∈ Finset.range (N+1),
      if k≤v then |cycleDelta k v| * t^v else 0) ≤ V)
    (D : Finset ℤ) (hD : ∀ i : ℤ, i∈D ↔ 1<‖normalizedPole s i‖*t)
    {n : ℕ} (hn : 0<n) (c : ℂ) (B : ℝ) (hB : ∀ S, tiltBudget k s V S c ≤ B) :
    ∀ᶠ x : Finset ℤ × ℕ in atTop,
      ‖PowerSeries.coeff (n+1) (poleProduct k s x.1) -
        c*PowerSeries.coeff n (poleProduct k s x.1) -
        c*(cycleDelta k (n+1):ℂ)*(∑ i ∈ x.1, normalizedPole s i^n) -
        ∑ i ∈ D,(normalizedPole s i-c)*normalizedPole s i^n*cappedAmplitude k x.1 (normalizedPole s) x.2 i‖ ≤ B/t^n := by
  have rp : (‖pole s 0‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (pole_ne_zero s 0))
  have nz (i : ℤ) : normalizedPole s i≠0 := div_ne_zero rp (pole_ne_zero s i)
  have inj : Function.Injective (normalizedPole s) := by
    intro i j h
    have eq := (div_eq_div_iff (pole_ne_zero s i) (pole_ne_zero s j)).mp h
    exact pole_injective s (mul_left_cancel₀ rp eq).symm
  have hw (i : ℤ) : ‖normalizedPole s i‖≤1 := by
    rw [normalizedPole_norm]
    exact (div_le_one (norm_pos_iff.mpr (pole_ne_zero s i))).2 (nearest_pole s i)
  filter_upwards [eventually_ge_atTop (D,n+1)] with x hx
  have h := tilted_finite_product hk t V ht var x.1 (normalizedPole s) inj.injOn
    (fun i _ => nz i) (fun i _ => hw i) hn hx.2 c
  have set : x.1.filter (fun i => 1<‖normalizedPole s i‖*t) = D := by
    ext i
    simp only [Finset.mem_filter,←hD i]
    exact ⟨And.right,fun hi => ⟨hx.1 hi,hi⟩⟩
  rw [←Finset.sum_filter,set] at h
  apply h.trans
  apply le_trans _ (div_le_div_of_nonneg_right (hB x.1) (pow_nonneg (zero_le_one.trans ht) n))
  unfold tiltBudget
  rw [div_mul_eq_mul_div]
  
/-- The finite cap and the finite pole set may both move. Their amplitudes
converge to the residues of the genuine permutation generating function
at every strictly retained pole. -/
theorem cappedAmplitude_tendsto {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s)
    (t V : ℝ) (ht : 1<t) (var : ∀ N, (∑ v ∈ Finset.range (N+1),
      if k≤v then |cycleDelta k v| * t^v else 0) ≤ V)
    (D : Finset ℤ) (hD : ∀ i : ℤ, i∈D ↔ 1<‖normalizedPole s i‖*t)
    (B : ℝ) (hB : ∀ S, tiltBudget k s V S 0 ≤ B) (i : ℤ) (hi : i∈D) :
    Tendsto (fun x : Finset ℤ × ℕ => cappedAmplitude k x.1 (normalizedPole s) x.2 i)
      atTop (𝓝 (poleAmplitude k s i)) := by
  let w := normalizedPole s
  let H := poleAmplitude k s
  let A := fun (x : Finset ℤ × ℕ) => cappedAmplitude k x.1 w x.2
  have bp : 0≤B := by simpa [tiltBudget] using hB ∅
  have tp := zero_lt_one.trans ht
  obtain ⟨a,M,a1,at',Mp,inside,actual⟩ := fixed_contour hk s ht D hD
  have ap := zero_lt_one.trans_le a1
  have rp : (‖pole s 0‖:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr (pole_ne_zero s 0))
  have inj : Function.Injective w := by
    intro i j h
    have eq := (div_eq_div_iff (pole_ne_zero s i) (pole_ne_zero s j)).mp h
    exact pole_injective s (mul_left_cancel₀ rp eq).symm
  apply finite_mode_identification atTop D w H A inj.injOn a1
    (C:=B*t+M+1) (by positivity) inside 2 _ i hi
  intro m hm
  let n := m-1
  have nm : n+1=m := by dsimp [n]; omega
  have approx := actual_tilt_eventually hk s t V ht.le var D hD (n:=n) (by dsimp [n]; omega) 0 B hB
  have near := Metric.tendsto_nhds.mp (product_coeff_joint hk hs m) (1/a^m) (by positivity)
  filter_upwards [approx,near] with x approx near
  let X := ∑ d ∈ D,A x d * w d^m
  let Y := ∑ d ∈ D,H d * w d^m
  let P := PowerSeries.coeff m (poleProduct k s x.1)
  let Z := (angularValue m k s:ℂ)
  have aa : ‖P-X‖ ≤ B/t^n := by
    simp only [zero_mul,sub_zero,nm] at approx
    have eq : (∑ d ∈ D,normalizedPole s d * normalizedPole s d^n *
        cappedAmplitude k x.1 (normalizedPole s) x.2 d)=X := by
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [A,w]
      rw [←nm,pow_succ]; ring
    rwa [eq] at approx
  have q : ‖P-Z‖ ≤ 1/a^m := by simpa only [dist_eq_norm] using near.le
  have r : ‖Z-Y‖ ≤ M/a^m := actual m
  have id : (∑ d ∈ D,(A x d-H d)*w d^m) = (X-P)+(P-Z)+(Z-Y) := by
    dsimp only [X,Y]
    simp only [sub_mul,Finset.sum_sub_distrib]
    ring
  have eb : B/t^n≤B*t/a^m := by
    rw [show B/t^n=B*t/t^m by rw [←nm,pow_succ]; field_simp]
    exact div_le_div_of_nonneg_left (mul_nonneg bp tp.le) (pow_pos ap _)
      (pow_le_pow_left₀ ap.le at'.le _)
  rw [id]
  apply ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans
  rw [norm_sub_rev X P]
  apply (add_le_add (add_le_add (aa.trans eb) q) r).trans_eq
  ring

/-- The moving-cutoff estimate is an inequality for the original
enumerator and its true principal and secondary pole amplitudes. -/
theorem angular_retained_bound {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s)
    (t V : ℝ) (ht : 1<t) (var : ∀ N, (∑ v ∈ Finset.range (N+1),
      if k≤v then |cycleDelta k v| * t^v else 0) ≤ V)
    (D : Finset ℤ) (hD : ∀ i : ℤ, i∈D ↔ 1<‖normalizedPole s i‖*t)
    (B₀ : ℝ) (hB₀ : ∀ S, tiltBudget k s V S 0 ≤ B₀)
    {n : ℕ} (hn : 2≤n) (c : ℂ) (B : ℝ) (hB : ∀ S, tiltBudget k s V S c ≤ B) :
    ‖(angularValue (n+1) k s:ℂ)-c*(angularValue n k s:ℂ)-
      c*(cycleDelta k (n+1):ℂ)*polePowerSum s n-
      ∑ i ∈ D,(normalizedPole s i-c)*normalizedPole s i^n*poleAmplitude k s i‖ ≤ B/t^n := by
  let w := normalizedPole s
  have sum0 : Tendsto (fun S : Finset ℤ => ∑ i ∈ S, w i^n) atTop (𝓝 (polePowerSum s n)) :=
    polePowerSum_hasSum s hn
  have proj : Tendsto (fun x : Finset ℤ × ℕ => x.1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro S
    filter_upwards [eventually_ge_atTop ((S,0):Finset ℤ × ℕ)] with x hx
    exact hx.1
  have cap : Tendsto (fun x : Finset ℤ × ℕ => ∑ i ∈ D,(w i-c)*w i^n*cappedAmplitude k x.1 w x.2 i)
      atTop (𝓝 (∑ i ∈ D,(w i-c)*w i^n*poleAmplitude k s i)) := by
    apply tendsto_finset_sum
    intro i hi
    exact (cappedAmplitude_tendsto hk hs t V ht var D hD B₀ hB₀ i hi).const_mul _
  have value := ((((product_coeff_joint hk hs (n+1)).sub ((product_coeff_joint hk hs n).const_mul c)).sub
    ((sum0.comp proj).const_mul (c*(cycleDelta k (n+1):ℂ)))).sub cap).norm
  exact le_of_tendsto value (actual_tilt_eventually hk s t V ht.le var D hD (by omega) c B hB)

end LongCycle
