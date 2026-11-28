import LongCycle.PoleProduct
import LongCycle.SmallSlope

noncomputable section
namespace LongCycle

open Complex Filter
open scoped BigOperators Topology ComplexConjugate

/-- The dimensionless squared radius at the first two-cycle transition. -/
theorem transition_radius {k : ℕ} (hk : 129 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    (h : s ≤ 14/5 * Real.sqrt (2*(k:ℝ)-1)) :
    ‖pole s 0‖^2 ≤ 5/3*(k:ℝ)*Real.pi^2 := by
  have hkr : 129 ≤ (k:ℝ) := by exact_mod_cast hk
  have pos : 0 ≤ 2*(k:ℝ)-1 := by linarith
  have sq := (sq_le_sq₀ hs (by positivity)).2 h
  rw [mul_pow, Real.sq_sqrt pos] at sq
  have pi2 : (49/5:ℝ) ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_d2, sq_nonneg (Real.pi-3.14)]
  rw [radius_sq]
  nlinarith only [sq, mul_nonneg (sub_nonneg.mpr pi2)
    (show 0 ≤ (5/3:ℝ)*k-1 by linarith),hkr]

def poleMultiplier (s : ℝ) (d : ℤ) : ℂ := (‖pole s 0‖:ℂ)/pole s d

theorem transition_power_bound {k : ℕ} (hk : 129 ≤ k) {s : ℝ}
    (hr : ‖pole s 0‖^2 ≤ 5/3*(k:ℝ)*Real.pi^2) {i : ℕ} (hi : 0 < i) :
    ‖poleMultiplier s ((i:ℤ)+1)‖^(k-1) ≤ 1 / (4*(i:ℝ)^2) := by
  let R := ‖pole s 0‖
  let P := ‖pole s ((i:ℤ)+1)‖
  let x := (4*Real.pi^2*(i:ℝ)*(i+1))/R^2
  let l := (k-1)/4
  have rp : 0 < R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have pp : 0 < P := norm_pos_iff.mpr (pole_ne_zero s ((i:ℤ)+1))
  have ip : 0 < (i:ℝ) := by exact_mod_cast hi
  have rl : R ≤ P := nearest_pole s _
  have rat₀ : 0 ≤ R/P := div_nonneg rp.le pp.le
  have rat₁ : R/P ≤ 1 := (div_le_one pp).2 rl
  have l0 : 5*k ≤ 21*l := by dsimp [l]; omega
  have lr : 5*(k:ℝ) ≤ 21*(l:ℝ) := by exact_mod_cast l0
  have hbase : R^2 ≤ 7*(l:ℝ)*Real.pi^2 := by
    exact hr.trans (mul_le_mul_of_nonneg_right (by linarith only [lr]) (sq_nonneg _))
  have xp : 0 ≤ x := by dsimp [x]; positivity
  have diff : (P/R)^2 = 1+x := by
    have t := pole_norm_sq s ((i:ℤ)+1)
    push_cast at t
    have t' := radius_sq s
    change P^2 = _ at t
    change R^2 = _ at t'
    rw [div_pow]
    dsimp only [x]
    field_simp
    nlinarith only [t,t']
  have main : 2*(i:ℝ) ≤ (1+x)^l := by
    apply le_trans _ (one_add_mul_le_pow (by linarith only [xp]) l)
    dsimp only [x]
    rw [←mul_div_assoc, ←sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos rp)]
    have mul := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ 4*(i:ℝ)*(i+1) by positivity)
    have quad : 14*(i:ℝ) ≤ 7+4*i*(i+1) := by
      nlinarith only [sq_nonneg (4*(i:ℝ)-5)]
    nlinarith only [mul, mul_le_mul_of_nonneg_right quad (sq_nonneg R)]
  have invb : (R/P)^(2*l) ≤ (2*(i:ℝ))⁻¹ := by
    have hh : 2*(i:ℝ) ≤ (P/R)^(2*l) := by simpa only [pow_mul,diff] using main
    have invh := one_div_le_one_div_of_le (mul_pos (by norm_num) ip) hh
    simpa only [one_div,←inv_pow,inv_div] using invh
  have exp : 2*l*2 ≤ k-1 := by dsimp [l]; omega
  change ‖(‖pole s 0‖:ℂ)/pole s ((i:ℤ)+1)‖^(k-1) ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  change (R/P)^(k-1) ≤ _
  calc
    _ ≤ (R/P)^(2*l*2) := pow_le_pow_of_le_one rat₀ rat₁ exp
    _ ≤ ((2*(i:ℝ))⁻¹)^2 := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) invb 2
    _ = _ := by rw [inv_pow,mul_pow]; norm_num [one_div]

private theorem grid_squared :
    Summable (fun j : ℕ => 1/((j:ℝ)+1)^2) ∧
      (∑' j : ℕ, 1/((j:ℝ)+1)^2) ≤ 2 := by
  have ⟨sm,h⟩ := reciprocal_grid (by norm_num : (0:ℝ)<1)
  let f (j : ℕ) := 1/((j:ℝ)+1)^2
  have eq : (fun j : ℕ => 1/(1+1*((j:ℝ)+1))^2) = fun j => f (j+1) := by
    ext j; dsimp [f]; push_cast; ring
  rw [eq] at sm h
  have sf : Summable f := (summable_nat_add_iff 1).mp sm
  refine ⟨sf,?_⟩
  change ∑' j, f j ≤ 2
  rw [sf.tsum_eq_zero_add]
  norm_num [f] at h ⊢
  linarith

/-- Paired summation after excluding the two principal poles. -/
theorem norm_secondary_tsum_le {F : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (bounds : ∀ i : ℕ, 0 < i →
      ‖F ((i:ℤ)+1)‖ ≤ C/(i:ℝ)^2 ∧ ‖F (-(i:ℤ))‖ ≤ C/(i:ℝ)^2) :
    Summable F ∧ ‖(∑' d, F d) - (F 0 + F 1)‖ ≤ 4*C := by
  let A (i : ℕ) := F ((i:ℤ)+1)
  let B (i : ℕ) := F (-((i:ℤ)+1))
  let g (i : ℕ) := C*(1/((i:ℝ)+1)^2)
  have ⟨sg',bg⟩ := grid_squared
  have sg : Summable g := sg'.mul_left _
  have ma (i : ℕ) : ‖A (i+1)‖ ≤ g i := by
    simpa [A,g,mul_one_div] using (bounds (i+1) (by omega)).1
  have mb (i : ℕ) : ‖B i‖ ≤ g i := by
    simpa [B,g,mul_one_div] using (bounds (i+1) (by omega)).2
  have sta := Summable.of_norm_bounded sg ma
  have stb := Summable.of_norm_bounded sg mb
  have sa : Summable A := (summable_nat_add_iff 1).mp sta
  have whole := sa.hasSum.of_add_one_of_neg_add_one stb.hasSum
  have ng : ∑' i, g i ≤ 2*C := by
    dsimp [g]
    rw [tsum_mul_left,mul_comm 2]
    exact mul_le_mul_of_nonneg_left bg hC
  have na := ((norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ma sg)).trans
    ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ma sg).tsum_le_tsum ma sg)).trans ng
  have nb := ((norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) mb sg)).trans
    ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) mb sg).tsum_le_tsum mb sg)).trans ng
  refine ⟨whole.summable, ?_⟩
  rw [whole.tsum_eq,sa.tsum_eq_zero_add]
  have ao : A 0 = F 1 := by simp [A]
  rw [ao]
  convert (norm_add_le (∑' i, A (i+1)) (∑' i, B i)).trans (add_le_add na nb) using 1 <;> ring_nf

theorem poleMultiplier_angle_bound {s : ℝ} (hs : 0 ≤ s) (d : ℤ) :
    ‖poleMultiplier s d - (Real.cos (principalAngle s) : ℂ)‖ ≤
      |1-2*(d:ℝ)| * Real.sin (principalAngle s) := by
  let R := ‖pole s 0‖
  let p := pole s d
  let a : ℝ := 1-2*(d:ℝ)
  have rp : 0 < R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have pp : 0 < ‖p‖ := norm_pos_iff.mpr (pole_ne_zero s d)
  have rc : (R:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  have rez : p.re = s := by simp [p,pole]
  have imz : p.im = a*Real.pi := by simp [p,a,pole]
  have az : (1:ℤ) ≤ |1-2*d| := by
    rcases le_or_gt d 0 with h|h
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have a1 : 1 ≤ |a| := by dsimp [a]; exact_mod_cast az
  have a2 := (sq_le_sq₀ (by norm_num) (abs_nonneg a)).2 a1
  simp only [one_pow,sq_abs] at a2
  have a4 := (sq_le_sq₀ (by norm_num) (sq_nonneg a)).2 a2
  have den : ‖p‖^2 = s^2 + (a*Real.pi)^2 := pole_norm_sq s d
  have rr : R^2 = s^2+Real.pi^2 := radius_sq s
  have num : ‖((R^2:ℝ):ℂ) - (s:ℂ)*p‖^2 = Real.pi^4+(s*a*Real.pi)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul,rez,imz,rr]
    ring
  have cmp : ‖((R^2:ℝ):ℂ) - (s:ℂ)*p‖ ≤ |a| * Real.pi*‖p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [num]
    simp only [mul_pow,sq_abs,den]
    nlinarith only [mul_le_mul_of_nonneg_right a4 (by positivity : 0 ≤ Real.pi^4)]
  have hcos : Real.cos (principalAngle s) = s/R := by
    rw [principalAngle_arg hs, Complex.cos_arg (pole_ne_zero s 0)]
    simp [R,pole]
  have hsin : Real.sin (principalAngle s) = Real.pi/R := by
    rw [principalAngle_arg hs, Complex.sin_arg]
    simp [R,pole]
  rw [hcos,hsin]
  change ‖(R:ℂ)/p-(↑(s/R):ℂ)‖ ≤ |a| * (Real.pi/R)
  have eq : (R:ℂ)/p-(↑(s/R):ℂ) = (((R^2:ℝ):ℂ) - (s:ℂ)*p)/((R:ℂ)*p) := by
    push_cast
    field_simp [rc,show p ≠ 0 from pole_ne_zero s d]
  rw [eq,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,
    div_le_iff₀ (mul_pos rp pp)]
  convert cmp using 1
  field_simp

theorem transition_unit_norm (s : ℝ) (d : ℤ) : ‖poleMultiplier s d‖ ≤ 1 := by
  simp only [poleMultiplier,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact (div_le_one (norm_pos_iff.mpr (pole_ne_zero _ _))).2 (nearest_pole s d)

theorem transition_norm_symm (s : ℝ) (i : ℕ) :
    ‖poleMultiplier s (-(i:ℤ))‖ = ‖poleMultiplier s ((i:ℤ)+1)‖ := by
  simp only [poleMultiplier,norm_div,pole_norm_symm]

private theorem paired_power_bound {k : ℕ} (hk : 129 ≤ k) {s : ℝ}
    (hr : ‖pole s 0‖^2 ≤ 5/3*(k:ℝ)*Real.pi^2) {i : ℕ} (hi : 0 < i) {d : ℤ}
    (hd : d = (i:ℤ)+1 ∨ d = -(i:ℤ)) :
    (∀ m, k-1 ≤ m → ‖poleMultiplier s d‖^m ≤ 1 / (4*(i:ℝ)^2)) ∧
    (∀ m, (k-1)*2 ≤ m → ‖poleMultiplier s d‖^m ≤ 1 / (16*(i:ℝ)^4)) := by
  have h := transition_power_bound hk hr hi
  have hbase : ‖poleMultiplier s d‖^(k-1) ≤ 1/(4*(i:ℝ)^2) := by
    rcases hd with rfl|rfl
    · exact h
    · rwa [transition_norm_symm]
  have mono {a b : ℕ} (hab : a ≤ b) := pow_le_pow_of_le_one (norm_nonneg (poleMultiplier s d))
    (transition_unit_norm s d) hab
  refine ⟨fun _ hm => (mono hm).trans hbase, fun _ hm => (mono hm).trans ?_⟩
  rw [pow_mul]
  calc
    _ ≤ (1/(4*(i:ℝ)^2))^2 := pow_le_pow_left₀ (by positivity) hbase 2
    _ = _ := by ring

private theorem transition_series_bound {k m : ℕ} (hk : 129 ≤ k) {s : ℝ}
    (hr : ‖pole s 0‖^2 ≤ 5/3*(k:ℝ)*Real.pi^2) (hm : k-1 ≤ m) :
    Summable (fun d => poleMultiplier s d ^ m) ∧
      ‖polePowerSum s m - (poleMultiplier s 0 ^ m + poleMultiplier s 1 ^ m)‖ ≤ 1 := by
  have h := norm_secondary_tsum_le (F:=fun d => poleMultiplier s d ^ m)
    (by norm_num : (0:ℝ) ≤ 1/4) (by
      intro i hi
      constructor
      · rw [norm_pow]; convert (paired_power_bound hk hr hi (Or.inl rfl)).1 m hm using 1; ring
      · rw [norm_pow]; convert (paired_power_bound hk hr hi (Or.inr rfl)).1 m hm using 1; ring)
  exact ⟨h.1,by simpa [polePowerSum,poleMultiplier] using h.2⟩

theorem principal_power_pair {s : ℝ} (hs : 0≤s) (m : ℕ) :
    poleMultiplier s 0 ^ m + poleMultiplier s 1 ^ m =
      (2*Real.cos ((m:ℝ)*principalAngle s) : ℝ) := by
  have h : poleMultiplier s 1 = conj (poleMultiplier s 0) := by simp [poleMultiplier,pole_conjugate]
  rw [h,←map_pow,Complex.add_conj]
  rw [poleMultiplier,unit_principal s hs,←Complex.exp_nat_mul,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

/-- Value and successive-degree phase error bounds throughout the transition
band, including the two-equal-cycles correction at the upper degree. -/
theorem transition_angular_bounds {k : ℕ} (hk : 129 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    (h : s ≤ 14/5 * Real.sqrt (2*(k:ℝ)-1)) :
    let n := 2*k-1
    let θ := principalAngle s
    |(n:ℝ)*angularValue n k s/2 - Real.cos ((n:ℝ)*θ)| ≤ 1/8 ∧
    |(((n+1:ℕ):ℝ)*angularValue (n+1) k s -
       Real.cos θ*((n:ℝ)*angularValue n k s))/(2*Real.sin θ) +
       Real.sin ((n:ℝ)*θ)| ≤ 15/16 := by
  let n := 2*k-1
  let θ := principalAngle s
  let c := Real.cos θ
  let y := Real.sin θ
  let u := poleMultiplier s
  let F (d : ℤ) := u d ^ n * (u d - (c:ℂ))
  have hr := transition_radius hk hs h
  have yp : 0 < y := sin_principalAngle_pos s
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn : n+1=2*k := by dsimp [n]; omega
  have ht : (k-1)*2 ≤ n := by dsimp [n]; omega
  have bounds (i : ℕ) (hi : 0 < i) (d : ℤ) (hd : d=(i:ℤ)+1 ∨ d = -(i:ℤ)) :
      ‖u d^n‖ ≤ (1/16)/(i:ℝ)^2 ∧ ‖F d‖ ≤ (3/16*y)/(i:ℝ)^2 := by
    have ip : 1 ≤ (i:ℝ) := by exact_mod_cast hi
    have nlt : 0 < (i:ℝ) := by linarith
    have mag := (paired_power_bound hk hr hi hd).2 n ht
    have freq : |1-2*(d:ℝ)| ≤ 2*(i:ℝ)+1 := by
      rcases hd with rfl|rfl
      · push_cast
        rw [abs_of_nonpos (by linarith)]
        linarith
      · push_cast
        rw [abs_of_nonneg (by linarith)]
        linarith
    have step := (poleMultiplier_angle_bound hs d).trans
      (mul_le_mul_of_nonneg_right freq yp.le)
    change ‖u d - (c:ℂ)‖ ≤ (2*(i:ℝ)+1)*y at step
    have i2 : (i:ℝ) ≤ (i:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ip) nlt.le]
    constructor
    · rw [norm_pow]
      apply mag.trans
      field_simp
      linarith only [ip,i2]
    · change ‖u d ^ n * (u d - (c:ℂ))‖ ≤ _
      rw [norm_mul,norm_pow]
      apply (mul_le_mul mag step (norm_nonneg _) (by positivity)).trans
      field_simp
      linarith only [ip,i2]
  have v0 := norm_secondary_tsum_le (F:=fun d => u d^n) (by norm_num : (0:ℝ)≤1/16)
    (fun i hi => ⟨(bounds i hi _ (Or.inl rfl)).1,(bounds i hi _ (Or.inr rfl)).1⟩)
  have w0 := norm_secondary_tsum_le (F:=F) (show 0≤3/16*y by positivity)
    (fun i hi => ⟨(bounds i hi _ (Or.inl rfl)).2,(bounds i hi _ (Or.inr rfl)).2⟩)
  have V : ‖polePowerSum s n - (2*Real.cos ((n:ℝ)*θ) : ℝ)‖ ≤ 1/4 := by
    rw [←principal_power_pair hs]
    convert v0.2 using 1
    norm_num
  have sn := (transition_series_bound hk hr (show k-1≤n by dsimp [n]; omega)).1
  have ss := (transition_series_bound hk hr (show k-1≤n+1 by dsimp [n]; omega)).1
  have fs : (∑' d, F d) = polePowerSum s (n+1) - (c:ℂ)*polePowerSum s n := by
    change _ = (∑' d, poleMultiplier s d ^ (n+1))-(c:ℂ)*∑' d, poleMultiplier s d ^ n
    rw [←tsum_mul_left, ←ss.tsum_sub (sn.mul_left (c:ℂ))]
    apply tsum_congr
    intro d
    dsimp only [F,u,poleMultiplier]
    ring
  have fp : F 0+F 1 = (-2*y*Real.sin ((n:ℝ)*θ) : ℝ) := by
    have eq : F 0+F 1 =
        (u 0^(n+1)+u 1^(n+1))-(c:ℂ)*(u 0^n+u 1^n) := by dsimp [F]; ring
    rw [eq, show u 0^(n+1)+u 1^(n+1) = _ from principal_power_pair hs (n+1),
      show u 0^n+u 1^n = _ from principal_power_pair hs n]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.cos_add]
    dsimp [θ,c,y]
    push_cast
    ring
  have W : ‖polePowerSum s (n+1) - (c:ℂ)*polePowerSum s n -
      (-2*y*Real.sin ((n:ℝ)*θ):ℝ)‖ ≤ (3/4)*y := by
    rw [←fs,←fp]
    convert w0.2 using 1
    ring
  have high : ‖polePowerSum s k‖ ≤ 3 := by
    have hb := (transition_series_bound hk hr (Nat.sub_le k 1)).2
    have un (d : ℤ) : ‖u d ^ k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (transition_unit_norm s d)
    calc
      _ ≤ ‖polePowerSum s k-(u 0^k+u 1^k)‖ + ‖u 0^k+u 1^k‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (polePowerSum s k-(u 0^k+u 1^k)) (u 0^k+u 1^k)
      _ ≤ 3 := by linarith only [hb, norm_add_le (u 0^k) (u 1^k),un 0,un 1]
  have ry : ‖pole s 0‖ * y = Real.pi := by
    rw [show y = Real.sin (pole s 0).arg from congrArg Real.sin (principalAngle_arg hs),
      Complex.norm_mul_sin_arg]
    simp [pole]
  have rsmall : 8*‖pole s 0‖ ≤ (k:ℝ)*Real.pi := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have k129 : 129 ≤ (k:ℝ) := by exact_mod_cast hk
    have kk : (64*(5/3):ℝ)*k ≤ (k:ℝ)^2 := by
      nlinarith only [mul_nonneg kp.le (show 0≤(k:ℝ)-64*(5/3) by linarith)]
    nlinarith only [hr,mul_le_mul_of_nonneg_right kk (sq_nonneg Real.pi)]
  have y8 : 8 ≤ (k:ℝ)*y := by
    apply (le_of_mul_le_mul_right (a:=‖pole s 0‖) _ (norm_pos_iff.mpr (pole_ne_zero s 0)))
    nlinarith only [rsmall,congrArg (fun x : ℝ => x*(k:ℝ)) ry]
  have cor : ‖polePowerSum s k ^ 2/(k:ℂ)‖ ≤ 9/8*y := by
    rw [norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ kp]
    have sq := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 high
    nlinarith only [sq,y8]
  have W' : ‖((polePowerSum s (n+1)+polePowerSum s k^2/(k:ℂ)) -
      (c:ℂ)*polePowerSum s n)-(-2*y*Real.sin ((n:ℝ)*θ):ℝ)‖ ≤ 15/8*y := by
    calc
      _ = ‖(polePowerSum s (n+1)-(c:ℂ)*polePowerSum s n-(-2*y*Real.sin ((n:ℝ)*θ):ℝ)) +
          polePowerSum s k^2/(k:ℂ)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le ..).trans (by linarith only [W,cor])
  have lo := angular_single_cycle (k:=k) (m:=n) (by omega) (by dsimp [n]; omega)
    (by dsimp [n]; omega) hs
  have up : ((n+1:ℕ):ℂ)*(angularValue (n+1) k s:ℂ) =
      polePowerSum s (n+1)+polePowerSum s k^2/(k:ℂ) := by
    rw [hn,Nat.cast_mul,Nat.cast_two,angular_two_cycle_transition (by omega : 3≤k) hs]
  rw [←lo] at V W'
  rw [←up] at W'
  have vreal : |(n:ℝ)*angularValue n k s-2*Real.cos ((n:ℝ)*θ)| ≤ 1/4 := by
    simpa only [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] using V
  have wreal : |(((n+1:ℕ):ℝ)*angularValue (n+1) k s-
      c*((n:ℝ)*angularValue n k s))-(-2*y*Real.sin ((n:ℝ)*θ))| ≤ 15/8*y := by
    simpa only [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] using W'
  change |(n:ℝ)*angularValue n k s/2-Real.cos ((n:ℝ)*θ)| ≤ 1/8 ∧
    |(((n+1:ℕ):ℝ)*angularValue (n+1) k s-c*((n:ℝ)*angularValue n k s))/(2*y)+Real.sin ((n:ℝ)*θ)| ≤ 15/16
  constructor
  · rw [abs_le] at vreal ⊢
    exact ⟨by linarith only [vreal.1],by linarith only [vreal.2]⟩
  · rw [abs_le] at wreal ⊢
    constructor
    · rw [←sub_le_iff_le_add,le_div_iff₀ (mul_pos (by norm_num) yp)]
      nlinarith only [wreal.1]
    · rw [←le_sub_iff_add_le,div_le_iff₀ (mul_pos (by norm_num) yp)]
      nlinarith only [wreal.2]

end LongCycle
