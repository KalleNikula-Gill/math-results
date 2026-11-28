import LongCycle.HighCoordinate

noncomputable section
namespace LongCycle
open Complex Filter
open scoped Topology BigOperators NNReal

/-- The pole-mass bound gains a square root of the order, uniformly in the
real parameter. It controls the whole truncated logarithm on a very short
enlargement of the circle through the first pair of poles. -/
theorem pole_mass_sqrt (s : ℝ) {j : ℕ} (hj : 2≤j) :
    poleWeightSum s j ≤ 2+4*‖pole s 0‖/(Real.pi*Real.sqrt j) := by
  let R := ‖pole s 0‖
  let h := Real.sqrt j*Real.pi/R
  let a (i : ℕ) := poleWeight s j ((i:ℤ)+1)
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have jp : 0<(j:ℝ) := by exact_mod_cast (by omega : 0<j)
  have hp : 0<h := div_pos (mul_pos (Real.sqrt_pos.2 jp) Real.pi_pos) rp
  have tail (i : ℕ) : a i ≤ 2*(1/(1+h*(i:ℝ))^2) := by
    let P := ‖pole s ((i:ℤ)+1)‖
    let x := 4*Real.pi^2*i^2/R^2
    let y := h*i
    have pp : 0<P := norm_pos_iff.mpr (pole_ne_zero s _)
    have xp : 0≤x := by dsimp [x]; positivity
    have yp : 0≤y := by dsimp [y]; positivity
    have ix := Nat.cast_nonneg (α:=ℝ) i
    have base : 1+x ≤ (P/R)^2 := by
      have t := pole_norm_sq s ((i:ℤ)+1)
      push_cast at t
      have t' := radius_sq s
      change P^2=_ at t
      change R^2=_ at t'
      rw [div_pow]
      dsimp only [x]
      field_simp
      nlinarith only [t,t',mul_nonneg ix (sq_nonneg Real.pi)]
    have lower : y^2 ≤ (j/2:ℕ)*x := by
      have jj : (j:ℝ) ≤ 4*((j/2:ℕ):ℝ) := by exact_mod_cast (by omega : j≤4*(j/2))
      dsimp only [y,h,x]
      rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt jp.le]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right jj (sq_nonneg (i:ℝ))]
    have bound : 1+y^2 ≤ (P/R)^j := by
      calc 1+y^2 ≤ 1+((j/2:ℕ):ℝ)*x := by linarith
           _ ≤ (1+x)^(j/2) := one_add_mul_le_pow (by linarith only [xp]) _
           _ ≤ ((P/R)^2)^(j/2) := pow_le_pow_left₀ (by positivity) base _
           _ ≤ _ := by
             rw [←pow_mul]
             exact pow_le_pow_right₀ ((one_le_div rp).2 (nearest_pole s _)) (by omega)
    have invBound := one_div_le_one_div_of_le (show 0<1+y^2 by positivity) bound
    change (R/P)^j ≤ 2*(1/(1+y)^2)
    apply le_trans (by simpa [one_div,←inv_pow] using invBound : (R/P)^j≤1/(1+y^2))
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (y-1)]
  have grid := reciprocal_grid hp
  have maj := grid.1.mul_left 2
  have ma (i : ℕ) : a (i+1) ≤ 2*(1/(1+h*((i:ℝ)+1))^2) := by simpa using tail (i+1)
  have ta := Summable.of_nonneg_of_le (fun i => by dsimp [a,poleWeight]; positivity) ma maj
  have upper : (∑' i, a (i+1)) ≤ 2/h := by
    apply (ta.tsum_le_tsum ma maj).trans
    rw [tsum_mul_left]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left grid.2 (by norm_num : (0:ℝ)≤2)
  have sa : Summable a := (summable_nat_add_iff 1).mp ta
  let f := poleWeight s j
  have p : HasSum (fun i : ℕ => f ((i:ℤ)+1)) (∑' i, a i) := sa.hasSum
  have q : HasSum (fun i : ℕ => f (-((i:ℤ)+1))) (∑' i, a (i+1)) := by
    apply ta.hasSum.congr_fun
    intro i
    have sym : f (-((i+1:ℕ):ℤ)) = a (i+1) := by simp only [a,f,poleWeight,pole_norm_symm]
    simpa using sym
  have all := (p.of_add_one_of_neg_add_one q).tsum_eq
  have z : f 0=1 := by simp [f,poleWeight,(norm_pos_iff.mpr (pole_ne_zero s 0)).ne']
  have a0 : a 0=1 := by
    simp [a,poleWeight,pole_conjugate,(norm_pos_iff.mpr (pole_ne_zero s 0)).ne']
  rw [sa.tsum_eq_zero_add,a0,z] at all
  have eq (d : ℤ) : ‖(‖pole s 0‖:ℂ)/pole s d‖^j=f d := by simp [f,poleWeight]
  unfold poleWeightSum
  simp_rw [eq]
  rw [all]
  change _ ≤ 2+4*R/(Real.pi*Real.sqrt j)
  have hh : 4*R/(Real.pi*Real.sqrt j) = 2*(2/h) := by dsimp only [h]; field_simp; ring
  rw [hh]
  linarith

/-- A telescoping estimate for the nonprincipal part of the logarithmic sum. -/
private theorem cubic_grid_tail (N : ℕ) :
    ∑ i ∈ Finset.range N, 1/(((i:ℝ)+1)*Real.sqrt ((i:ℝ)+1)) ≤ 3 := by
  let f (i : ℕ) := 1/Real.sqrt ((i:ℝ)+1)
  have step (i : ℕ) : 1/(((i:ℝ)+2)*Real.sqrt ((i:ℝ)+2)) ≤ 2*(f i-f (i+1)) := by
    let a := Real.sqrt ((i:ℝ)+1)
    let b := Real.sqrt ((i:ℝ)+2)
    have ap : 0<a := Real.sqrt_pos.2 (by positivity)
    have bp : 0<b := Real.sqrt_pos.2 (by positivity)
    have ab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have a2 : a^2=(i:ℝ)+1 := Real.sq_sqrt (by positivity)
    have b2 : b^2=(i:ℝ)+2 := Real.sq_sqrt (by positivity)
    have diff : (b-a)*(a+b)=1 := by nlinarith only [a2,b2]
    have eq : 1/a-1/b=1/(a*b*(a+b)) := by
      field_simp
      nlinarith only [diff]
    have za : f i = 1/a := rfl
    have zb : f (i+1)=1/b := by dsimp [f,b]; push_cast; rw [show (i:ℝ)+1+1=i+2 by ring]
    rw [za,zb,eq,←b2,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [Real.sqrt_sq bp.le]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul ab (add_le_add_right ab b) (by positivity) bp.le) bp.le]
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_add,Real.sqrt_one,one_mul,div_one]
    have b := Finset.sum_le_sum (fun i (_ : i∈Finset.range n) => step i)
    have tel : ∑ i ∈ Finset.range n, (f i-f (i+1)) = f 0-f n := by
      rw [←neg_sub (f n) (f 0),←Finset.sum_range_sub f n,←Finset.sum_neg_distrib]; simp
    rw [←Finset.mul_sum,tel,show f 0=1 by simp [f]] at b
    have pos : 0≤f n := by dsimp [f]; positivity
    simp only [Nat.cast_add,Nat.cast_one,show ∀ a:ℝ, a+1+1=a+2 by intro a; ring]
    linarith only [b,pos]

def cubicScale (k : ℕ) (s : ℝ) : ℝ := (k:ℝ)+‖pole s 0‖^2/12

def cubicRadius (k : ℕ) (s : ℝ) (hk : 2≤k) : ℝ≥0 :=
  ⟨‖pole s 0‖*(1+1/cubicScale k s),by dsimp [cubicScale]; positivity⟩

/-- The complete logarithmic polynomial on the inner disk has a linear bound
in k and the primary radius. -/
theorem cubic_polynomial_bound {k : ℕ} (hk : 2≤k) {s : ℝ} (hs : 0≤s) {z : ℂ}
    (hz : ‖z‖ ≤ cubicRadius k s hk) :
    ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ 6*k+12*‖pole s 0‖ := by
  let R := ‖pole s 0‖
  let D := cubicScale k s
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have kr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kd : (k:ℝ)≤D := by dsimp [D,cubicScale]; nlinarith only [sq_nonneg (‖pole s 0‖)]
  have dp : 0<D := by linarith
  have ratio : (1+1/D)^k ≤ 3 := by
    calc
      _ ≤ Real.exp (1/D)^k := pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (1/D)]) _
      _ = Real.exp ((k:ℝ)/D) := by rw [←Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one dp).2 kd)
      _ ≤ 3 := by
        have h := Real.abs_exp_sub_one_sub_id_le (x:=1) (by norm_num)
        norm_num at h
        linarith [(abs_le.mp h).2]
  let g (j : ℕ) := if j=0 then (0:ℂ) else (cycleKernel j s : ℂ)*z^j/(j.factorial:ℂ)
  have eq : ((truncatedCycles k s).map Complex.ofRealHom).eval z = ∑ j ∈ Finset.range k, g j := by
    simp only [truncatedCycles,Polynomial.map_sum,Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases a : j=0 <;> simp [g,a,Polynomial.eval_monomial,div_mul_eq_mul_div]
  have bound (j : ℕ) (hj : j ∈ Finset.range k) :
      ‖g j‖ ≤ 6+4*R*(if j=0 then 0 else 1/((j:ℝ)*Real.sqrt j)) := by
    rcases j with _|i
    · simp [g]
    simp only [Nat.succ_ne_zero,if_false]
    have jk := (Finset.mem_range.mp hj).le
    have powb : ‖z‖^(i+1) ≤ R^(i+1)*3 := by
      change ‖z‖ ≤ R*(1+1/D) at hz
      apply (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by linarith [one_div_pos.mpr dp]) jk).trans ratio) (by positivity)
    have fact : (0:ℝ)<(i+1).factorial := by positivity
    simp only [g,Nat.succ_ne_zero,if_false,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_natCast]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left powb (abs_nonneg _)) fact.le).trans
    by_cases ii : i=0
    · subst i
      have hb := cycleKernel_factorial_bound hs 1 (by norm_num)
      norm_num at hb ⊢
      have le1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
      nlinarith only [mul_le_mul_of_nonneg_right (hb.trans le1) rp.le,rp]
    have sr : (0:ℝ)<Real.sqrt (i+1:ℕ) := Real.sqrt_pos.2 (by positivity)
    have ih : (1:ℝ) ≤ (i+1:ℕ) := by exact_mod_cast (by omega : 1≤ i+1)
    have kb := (scaled_kernel_bound s hs i (by omega)).trans (pole_mass_sqrt s (j:=i+1) (by omega))
    change |cycleKernel (i+1) s| *R^(i+1)/(i.factorial:ℝ) ≤ 2+4*R/(Real.pi*Real.sqrt (i+1:ℕ)) at kb
    have pi := Real.pi_gt_three.le
    have den : (0:ℝ) < i.factorial := by positivity
    let J : ℝ := (i+1:ℕ)
    have jp : 0<J := by dsimp [J]; positivity
    have jp1 : 1≤J := ih
    change |cycleKernel (i+1) s| *(R^(i+1)*3)/((i+1).factorial:ℝ) ≤
      6+4*R*(1/(J*Real.sqrt J))
    calc
      _ = (3/J)*(|cycleKernel (i+1) s| *R^(i+1)/(i.factorial:ℝ)) := by
        rw [Nat.factorial_succ,Nat.cast_mul]; dsimp [J]; ring
      _ ≤ (3/J)*(2+4*R/(Real.pi*Real.sqrt J)) := mul_le_mul_of_nonneg_left kb (by positivity)
      _ = 6/J+(12/Real.pi)*R*(1/(J*Real.sqrt J)) := by ring
      _ ≤ _ := by
        apply add_le_add
        · rw [div_le_iff₀ jp]; linarith only [jp1]
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ rp.le
          rw [div_le_iff₀ Real.pi_pos]; linarith only [pi]
  have p := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at p
  have comp : (∑ j ∈ Finset.range k, if j=0 then (0:ℝ) else 1/((j:ℝ)*Real.sqrt j)) ≤ 3 := by
    rcases k with _|i
    · simp
    rw [Finset.sum_range_succ']
    simpa using cubic_grid_tail i
  rw [eq]
  apply (norm_sum_le ..).trans
  apply p.trans
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (k:ℝ)*6+4*R*_ ≤ 6*k+12*R
  linarith only [mul_le_mul_of_nonneg_left comp (by positivity : 0≤4*R)]

end LongCycle
