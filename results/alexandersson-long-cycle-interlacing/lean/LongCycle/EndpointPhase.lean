import LongCycle.PhaseDerivative
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace LongCycle
open Real
open scoped BigOperators

/-- The first omitted bracket index at scale c. -/
def endpointIndex (n : ℕ) (c : ℝ) : ℕ := ⌈Real.sqrt n / c⌉₊

/-- The boundary between the bracket and phase ranges. -/
def endpointCoordinate (n : ℕ) (c : ℝ) : ℝ := n / (endpointIndex n c : ℝ)

theorem endpoint_arctan_bounds (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ v - Real.arctan v ∧ v - Real.arctan v ≤ v^3/3 := by
  have lo : Monotone (fun x : ℝ => x - Real.arctan x) := by
    apply monotone_of_hasDerivAt_nonneg
      (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x))
    intro x
    change 0 ≤ 1 - 1/(1+x^2)
    have hd : 0 < 1+x^2 := by positivity
    have : 1/(1+x^2) ≤ 1 := (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg x])
    linarith
  have hi : Monotone (fun x : ℝ => x^3/3 - x + Real.arctan x) := by
    apply monotone_of_hasDerivAt_nonneg (fun x =>
      ((((hasDerivAt_id x).fun_pow 3).div_const 3).sub (hasDerivAt_id x)).add
        (Real.hasDerivAt_arctan x))
    intro x
    change 0 ≤ (3*x^2*1)/3-1+1/(1+x^2)
    have hd : 0 < 1+x^2 := by positivity
    rw [←sub_nonneg]
    field_simp [hd]
    nlinarith [sq_nonneg (x^2)]
  have h1 := lo hv
  have h2 := hi hv
  simp only [Real.arctan_zero, sub_zero, zero_pow (by decide : 3≠0), zero_div, add_zero] at h1 h2
  exact ⟨h1, by linarith⟩

theorem principalAngle_positive_axis {s : ℝ} (hs : 0 < s) :
    principalAngle s = Real.arctan (Real.pi/s) := by
  rw [principalAngle, ← Real.arctan_inv_of_pos (div_pos hs Real.pi_pos), inv_div]

private theorem sqrt_at_least_sixteen {n : ℕ} (hn : 256 ≤ n) : 16 ≤ Real.sqrt n := by
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  exact Real.le_sqrt_of_sq_le (by rw [show (16:ℝ)^2=256 by norm_num]; exact hn')

theorem endpoint_index_bounds {n : ℕ} {c : ℝ} (hn : 256 ≤ n) (hc : 12/5 ≤ c) :
    0 < (endpointIndex n c : ℝ) ∧
      (endpointIndex n c : ℝ) ≤ Real.sqrt n / 2 := by
  have hc' : 0 < c := by linarith
  have hr := sqrt_at_least_sixteen hn
  have hr' : 0 < Real.sqrt n := by linarith
  have hlo := Nat.le_ceil (Real.sqrt n / c)
  have hhi := Nat.ceil_lt_add_one (div_nonneg hr'.le hc'.le)
  have hc'' : 2 < c := by linarith
  have hvc : Real.sqrt n / c ≤ 5/12 * Real.sqrt n := (div_le_iff₀ hc').2 (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hr'.le])
  exact ⟨(div_pos hr' hc').trans_le hlo, hhi.le.trans (by linarith)⟩

/-- The angular endpoint comparison, for every cutoff c at least 12/5.
The two conclusions cover the regular phase and the rescaled first transition. -/
theorem moving_endpoint_angles {n : ℕ} {c : ℝ} (hn : 256 ≤ n) (hc : 12/5 ≤ c) :
    |((n:ℝ)+1)*principalAngle (endpointCoordinate n c) -
       (endpointIndex n c : ℝ)*Real.pi| ≤ 1/10 ∧
    |(n:ℝ)*principalAngle (endpointCoordinate n c) -
       (endpointIndex n c : ℝ)*Real.pi| ≤ 1/10 := by
  let N : ℝ := n
  let J : ℝ := endpointIndex n c
  let r : ℝ := Real.sqrt n
  have hN : 256 ≤ N := by change (256:ℝ) ≤ n; exact_mod_cast hn
  have hNp : 0 < N := by linarith
  have hr : 16 ≤ r := sqrt_at_least_sixteen hn
  have hrp : 0 < r := by linarith
  have hr2 : r^2 = N := Real.sq_sqrt hNp.le
  obtain ⟨hJp,hJ⟩ := endpoint_index_bounds hn hc
  change 0 < J at hJp
  change J ≤ r/2 at hJ
  let v := Real.pi*J/N
  have hv : 0 ≤ v := (div_pos (mul_pos Real.pi_pos hJp) hNp).le
  have hθ : principalAngle (endpointCoordinate n c) = Real.arctan v := by
    change principalAngle (N/J) = Real.arctan v
    rw [principalAngle_positive_axis (div_pos hNp hJp)]
    change Real.arctan (Real.pi/(N/J)) = Real.arctan (Real.pi*J/N)
    congr 1
    field_simp
  have hvN : v*N = Real.pi*J := div_mul_cancel₀ _ hNp.ne'
  have hvr : v*r ≤ 8/5 := by
    have : v*r*r ≤ 8/5*r := by
      rw [mul_assoc, ←sq, hr2, hvN]
      have hp : Real.pi ≤ 16/5 := Real.pi_lt_d2.le.trans (by norm_num)
      calc
        Real.pi*J ≤ Real.pi*(r/2) := mul_le_mul_of_nonneg_left hJ Real.pi_pos.le
        _ ≤ (16/5)*(r/2) := mul_le_mul_of_nonneg_right hp (by positivity)
        _ = _ := by ring
    exact (mul_le_mul_iff_left₀ hrp).1 this
  have hvsmall : v ≤ 1/10 := by
    nlinarith only [hvr,mul_nonneg hv (sub_nonneg.mpr hr)]
  have hv2 : N*v^2 ≤ (8/5)^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hv hrp.le) hvr 2
    rw [mul_pow,hr2,mul_comm] at h
    exact h
  have hv3 : (N+1)*v^3/3 ≤ 1/10 := by
    have hb : (N*v^2)*v ≤ (8/5)^2*(1/10) :=
      mul_le_mul hv2 hvsmall hv (by norm_num)
    have hb' := pow_le_pow_left₀ hv hvsmall 3
    nlinarith only [hb,hb']
  have ⟨hd0,hd⟩ := endpoint_arctan_bounds v hv
  have hdiff := mul_le_mul_of_nonneg_left hd (show 0 ≤ N+1 by linarith)
  have hpos := mul_nonneg (show 0 ≤ N+1 by linarith) hd0
  have hdn0 := mul_nonneg hNp.le hd0
  change |(N+1)*principalAngle _-J*Real.pi| ≤ _ ∧ |N*principalAngle _-J*Real.pi| ≤ _
  rw [hθ]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [hdiff,hpos,hdn0,hd0,hvN,hv,hvsmall,hv3]

/-- Exponential suppression of every individual cycle polynomial, at any degree. -/
theorem cycleKernel_factorial_bound {s : ℝ} (hs : 0 ≤ s) (j : ℕ) (hj : 1 ≤ j) :
    |cycleKernel j s| ≤ (j.factorial:ℝ)*Real.exp (-s) := by
  let q := Real.exp (-s)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  by_cases ha : a=0
  · subst a
    change |(-q)/(1-(-q))| ≤ ((1:ℕ).factorial:ℝ)*q
    simp only [abs_div,abs_neg,abs_of_pos hq,Nat.factorial_one,Nat.cast_one,one_mul]
    rw [abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg q]
  have ha2 : 2 ≤ a+1 := by omega
  have he (σ : Equiv.Perm (Fin (a+1))) : |if Allowed (a+1) σ then (-q)^exc σ else 0| ≤ q := by
    split_ifs with h
    · have hσ := cycle_has_excedance ha2 h
      rw [abs_pow,abs_neg,abs_of_pos hq]
      simpa using (pow_le_pow_of_le_one hq.le hq1 hσ)
    · simp [hq.le]
  have hsum : |(realE (a+1) (a+1)).eval (-q)| ≤ ((a+1).factorial:ℝ)*q := by
    rw [realE_eval]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin (a+1)), q := Finset.sum_le_sum (fun σ _ => he σ)
      _ = _ := by simp [Fintype.card_perm]
  rw [cycleKernel,if_neg (by omega : a+1≠1)]
  change |(realE (a+1) (a+1)).eval (-q)/(1-(-q))^(a+1)| ≤ _
  have hd : 0 < (1-(-q))^(a+1) := pow_pos (by linarith) _
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact hsum.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))

/-- A direct bound for the correction deep in the exponentially decaying range. -/
theorem principalP_small_cutoff {s : ℝ} (hs : 40 ≤ s) {m : ℕ} (hm : m ≤ 9) :
    ‖principalP m s‖ ≤ 1/10 := by
  have hs' : 0 ≤ s := by linarith
  have hR : ‖pole s 0‖ ≤ s+4 := by
    rw [←sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ s+4),radius_sq]
    have hp := (sq_le_sq₀ Real.pi_pos.le (by norm_num : (0:ℝ)≤4)).mpr Real.pi_lt_four.le
    nlinarith only [hp,hs]
  have hi (a : ℕ) (ha : a ∈ Finset.range m) :
      ‖(cycleKernel (a+1) s : ℂ)*pole s 0^(a+1)/((a+1).factorial:ℂ)‖ ≤
        Real.exp (-s)*(s+4)^9 := by
    have ha9 : a+1≤9 := by have := Finset.mem_range.mp ha; omega
    have hfa : 0 < ((a+1).factorial:ℝ) := by positivity
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_natCast,
      div_le_iff₀ hfa]
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) hR (a+1)).trans
      (pow_le_pow_right₀ (by linarith : 1≤s+4) ha9)
    have b := mul_le_mul (cycleKernel_factorial_bound hs' (a+1) (by omega))
      hpow (by positivity) (by positivity)
    calc
      _ ≤ _ := b
      _ = _ := by ring
  have hmR : (m:ℝ) ≤ 9 := by exact_mod_cast hm
  have hp_sum : ‖principalP m s‖ ≤ 9*(Real.exp (-s)*(s+4)^9) := by
    rw [principalP]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ Finset.range m, Real.exp (-s)*(s+4)^9 := Finset.sum_le_sum hi
      _ = (m:ℝ)*(Real.exp (-s)*(s+4)^9) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hmR (by positivity)
  have grow : s+4 ≤ 44*Real.exp ((s-40)/44) := by
    linarith [Real.add_one_le_exp ((s-40)/44)]
  have grow9 := pow_le_pow_left₀ (by linarith : 0 ≤ s+4) grow 9
  rw [mul_pow, ←Real.exp_nat_mul] at grow9
  have b := mul_le_mul_of_nonneg_left grow9 (Real.exp_pos (-s)).le
  have hb : Real.exp (-s)*(s+4)^9 ≤ 44^9*Real.exp (-40) := by
    apply b.trans
    rw [mul_left_comm,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  have e1 : (8:ℝ)/3 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    exact h
  have e40 := pow_le_pow_left₀ (by norm_num : 0 ≤ (8:ℝ)/3) e1 40
  rw [←Real.exp_nat_mul] at e40
  norm_num at e40
  have h40 : 9*(44^9*Real.exp (-40)) ≤ (1:ℝ)/10 := by
    rw [Real.exp_neg]
    field_simp
    linarith only [e40]
  linarith only [hp_sum,hb,h40]

theorem small_cutoff_endpoint_coordinate {n : ℕ} (hn : 256 ≤ n) :
    40 ≤ endpointCoordinate n 3 := by
  let r := Real.sqrt n
  have hr : 16 ≤ r := sqrt_at_least_sixteen hn
  have hr2 : r^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hi := (Nat.ceil_lt_add_one (by positivity : 0 ≤ r/3)).le
  have hp := (endpoint_index_bounds (c:=3) hn (by norm_num)).1
  unfold endpointCoordinate
  apply (le_div_iff₀ hp).2
  change 40*((⌈r/3⌉₊:ℕ):ℝ) ≤ n
  nlinarith only [hi,hr,hr2,mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hr)]

/-- Endpoint for the actual regular phase for k≤10 with c=3. -/
theorem small_cutoff_endpoint_phase {n k : ℕ} (hn : 256 ≤ n) (hk : k ≤ 10) :
    |principalPhase n (k-1) (endpointCoordinate n 3) -
       (endpointIndex n 3 : ℝ)*Real.pi| ≤ 1/5 := by
  have hθ := (moving_endpoint_angles (c:=3) hn (by norm_num)).1
  have hp := (Complex.abs_im_le_norm _).trans
    (principalP_small_cutoff (small_cutoff_endpoint_coordinate hn) (by omega : k-1 ≤ 9))
  rw [principalPhase,add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [hθ,hp])

/-- Uniform location of the moving interface, including all first transitions
with n=2k−1 and k≥129. -/
theorem endpoint_geometry {n : ℕ} {c : ℝ} (hn : 256 ≤ n) (hc : 12/5 ≤ c) :
    1 ≤ endpointIndex n c ∧ (endpointIndex n c : ℝ) < (n:ℝ)/2 ∧
    2*Real.sqrt n ≤ endpointCoordinate n c ∧ endpointCoordinate n c ≤ c*Real.sqrt n := by
  let r := Real.sqrt n
  let J : ℝ := endpointIndex n c
  have hr : 16 ≤ r := sqrt_at_least_sixteen hn
  have hr' : 0 < r := by linarith
  have hr2 : r^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨hp,hi⟩ := endpoint_index_bounds hn hc
  change 0 < J at hp
  change J ≤ r/2 at hi
  have hJnat : 0 < endpointIndex n c := by exact_mod_cast (show 0 < (endpointIndex n c:ℝ) from hp)
  have hl : r ≤ J*c := (div_le_iff₀ (by linarith : 0 < c)).1 (Nat.le_ceil (r/c))
  refine ⟨hJnat,?_,(le_div_iff₀ hp).2 ?_,(div_le_iff₀ hp).2 ?_⟩
  · change J < (n:ℝ)/2
    nlinarith only [hr,hr2,hi,mul_nonneg hr'.le (sub_nonneg.mpr hr)]
  · change 2*r*J ≤ (n:ℝ)
    nlinarith only [mul_le_mul_of_nonneg_left hi hr'.le,hr2]
  · change (n:ℝ) ≤ c*r*J
    nlinarith only [mul_le_mul_of_nonneg_left hl hr'.le,hr2]

theorem transition_endpoint_index {n : ℕ} (hn : 256 ≤ n) :
    (endpointIndex n (14/5) : ℝ) ≤ (47/112)*Real.sqrt n := by
  have hr := sqrt_at_least_sixteen hn
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt n /(14/5))
  change (⌈Real.sqrt n /(14/5)⌉₊ : ℝ) ≤ _
  linarith

/-- A cosine bound throughout an endpoint segment, with the required sign. -/
theorem endpoint_cosine_margin {x ε : ℝ} {J : ℕ} (hx : |x-(J:ℝ)*Real.pi| ≤ ε) :
    1-ε^2/2 ≤ (-1:ℝ)^J * Real.cos x := by
  let y := x-(J:ℝ)*Real.pi
  have hy : |y| ≤ ε := hx
  have hzero : 0 ≤ ε := (abs_nonneg _).trans hy
  have hy2 : y^2 ≤ ε^2 := by simpa using (sq_le_sq₀ (abs_nonneg y) hzero).2 hy
  have hsin := Real.sin_sq_le_sq (x:=y/2)
  have htrig := Real.sin_sq_add_cos_sq (y/2)
  have hcos := Real.cos_two_mul' (y/2)
  rw [show 2*(y/2) = y by ring] at hcos
  have hcx : Real.cos x = (-1:ℝ)^J * Real.cos y := by
    rw [←Real.cos_add_nat_mul_pi]
    congr 1
    dsimp [y]
    ring
  rw [hcx,←mul_assoc,←mul_pow]
  norm_num
  nlinarith only [hy2,hsin,htrig,hcos]

end LongCycle
