import LongCycle.SecondaryVertical
import LongCycle.UniformEndpoint
import LongCycle.SmallSlope

noncomputable section
namespace LongCycle
open Real Complex
open scoped BigOperators

private theorem exp_recip {x : ℝ} (hx : x<1) :
    Real.exp x ≤ 1/(1-x) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have h' : 1-x ≤ 1/Real.exp x := by rw [one_div]; linarith only [h]
  exact (le_div_iff₀ (by linarith : 0<1-x)).mpr (by linarith only [(le_div_iff₀ (Real.exp_pos _)).mp h'])

/-- Geometry of an odd pole retained with tilt 1/2. -/
private theorem retained_geometry {m i : ℕ} {s : ℝ} (hm : 10≤m) (hi : 1 ≤ i)
    (hr : Real.exp (-(1/(2*((m:ℝ)+1)))) ≤ ‖pole s 0‖/‖pole s (-(i:ℤ))‖) :
    let K := (m:ℝ)+1
    let R := ‖pole s 0‖
    let U := ‖pole s (-(i:ℤ))‖
    U/R ≤ Real.exp (1/(2*K)) ∧ (((2*(i:ℝ)+1)^2-1)*Real.pi^2)*m ≤ R^2 ∧
      7*K*Real.pi^2 ≤ s^2 := by
  let K := (m:ℝ)+1
  let R := ‖pole s 0‖
  let U := ‖pole s (-(i:ℤ))‖
  let r := 2*(i:ℝ)+1
  let D := (r^2-1)*Real.pi^2
  have mp : (10:ℝ)≤m := by exact_mod_cast hm
  have ip : (1:ℝ)≤ i := by exact_mod_cast hi
  have kp : 0<K := by dsimp [K]; positivity
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have up : 0<U := norm_pos_iff.mpr (pole_ne_zero s _)
  change Real.exp (-(1/(2*K))) ≤ R/U at hr
  have a : 0 < Real.exp (1/(2*K)) := Real.exp_pos _
  rw [Real.exp_neg,←one_div] at hr
  have b := (div_le_div_iff₀ a up).mp hr
  have ux : U/R ≤ Real.exp (1/(2*K)) := (div_le_iff₀ rp).mpr (by linarith only [b])
  have e := pow_le_pow_left₀ (div_nonneg up.le rp.le) ux 2
  rw [div_pow,←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(1/(2*K))=1/K by norm_num; field_simp] at e
  have hsmall : 1/K<1 := (div_lt_iff₀ kp).mpr (by dsimp [K]; linarith only [mp])
  have e' := e.trans (exp_recip hsmall)
  rw [show 1-1/K = (m:ℝ)/K by dsimp [K]; field_simp;ring] at e'
  have mpos : (0:ℝ)<m := by linarith only [mp]
  have c := (div_le_div_iff₀ (sq_pos_of_pos rp) (div_pos mpos kp)).mp e'
  have eU : U^2*(m:ℝ) ≤ R^2*K := by
    have := (mul_le_mul_iff_left₀ kp).mpr c
    rw [mul_assoc,div_mul_cancel₀ _ kp.ne'] at this
    linarith only [this]
  have d : U^2=R^2+D := by
    dsimp [U,R,D,r]
    rw [pole_norm_sq,radius_sq]
    push_cast
    ring
  have dsmall : D*m≤R^2 := by dsimp [K] at eU; rw [d] at eU; linarith only [eU]
  have r3 : 3≤r := by dsimp [r]; linarith
  have d8 : 8*Real.pi^2≤D := by
    have p := (sq_le_sq₀ (by norm_num) (by linarith : 0≤r)).mpr r3
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_right p (sq_nonneg Real.pi)]
  have rs : R^2=s^2+Real.pi^2 := radius_sq s
  change U/R ≤ _ ∧ D*m≤R^2 ∧ 7*K*Real.pi^2≤s^2
  refine ⟨ux,dsmall,?_⟩
  dsimp [K]
  nlinarith only [dsmall,rs,mul_le_mul_of_nonneg_right d8 mpos.le,
    mul_le_mul_of_nonneg_right mp (sq_nonneg Real.pi)]

/-- The variation of the exponent at every retained secondary pole is bounded
by its separation in the odd index. -/
theorem retained_cutoff_variation {m i : ℕ} {s : ℝ} (hm : 10≤m) (hi : 1 ≤ i) (hs : 0≤s)
    (hr : Real.exp (-(1/(2*((m:ℝ)+1)))) ≤ ‖pole s 0‖/‖pole s (-(i:ℤ))‖) :
    ‖cutoffAtPole m s (-(i:ℤ))-principalP m s‖ ≤ 2*(i:ℝ) := by
  have ⟨hu,_,slow⟩ := retained_geometry hm hi hr
  let K := (m:ℝ)+1
  let R := ‖pole s 0‖
  let U := ‖pole s (-(i:ℤ))‖
  change U/R ≤ Real.exp (1/(2*K)) at hu
  change 7*K*Real.pi^2≤s^2 at slow
  have mp : (10:ℝ)≤m := by exact_mod_cast hm
  have k11 : 11≤K := by dsimp [K]; linarith only [mp]
  have kp : 0<K := by linarith only [k11]
  have p9 : (9:ℝ)≤Real.pi^2 := by nlinarith only [(sq_le_sq₀ (by norm_num) Real.pi_pos.le).mpr Real.pi_gt_three.le]
  have s24 : 24≤s := by
    apply (sq_le_sq₀ (by norm_num) hs).mp
    nlinarith only [slow,mul_le_mul_of_nonneg_right k11 (sq_nonneg Real.pi),p9]
  have sp : 0<s := by linarith only [s24]
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have up : 0<U := norm_pos_iff.mpr (pole_ne_zero s _)
  have hb : (U/s)^m ≤ Real.exp (4/7:ℝ) := by
    rw [show U/s=(U/R)*(R/s) by field_simp,mul_pow]
    have h1 := pow_le_pow_left₀ (div_nonneg up.le rp.le) hu m
    rw [←Real.exp_nat_mul] at h1
    have h2 := endpoint_radius_power sp m
    have P := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    refine P.trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    have y1 : (m:ℝ)*(1/(2*K)) ≤ 1/2 := by
      rw [mul_one_div,div_le_iff₀ (by positivity : 0<2*K)]
      dsimp [K]; linarith
    have y2 : (m:ℝ)*Real.pi^2/(2*s^2) ≤ 1/14 :=
      (div_le_iff₀ (by positivity)).mpr (by dsimp [K] at slow; nlinarith only [slow,sq_nonneg Real.pi])
    linarith only [y1,y2]
  have ex := pow_le_pow_left₀ (Real.exp_pos _).le (exp_recip (by norm_num : (1/28:ℝ)<1)) 16
  rw [←Real.exp_nat_mul] at ex
  norm_num at ex
  have hU : (U/s)^m≤9/5 := hb.trans (by linarith only [ex])
  have h1 : 1/s ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) s24
  have hroot : (3:ℝ)≤Real.sqrt m := Real.le_sqrt_of_sq_le (by norm_num; omega)
  have h2 : (2/5)/Real.sqrt m ≤ (2/5)/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hroot
  have pb : Real.pi ≤ 63/20 := Real.pi_lt_d2.le.trans (by norm_num)
  have est := mul_le_mul (mul_le_mul pb hU (by positivity) (by norm_num))
    (add_le_add h1 h2) (by positivity) (by norm_num)
  have e : Real.pi*(U/s)^m*(1/s+2/5/Real.sqrt m) ≤ 1 := est.trans (by norm_num)
  have V := pole_cutoff_vertical_bound m (by omega) sp i
  change _ ≤ (2*(i:ℝ)*Real.pi)*(U/s)^m*(1/s+2/5/Real.sqrt m) at V
  nlinarith only [V,mul_le_mul_of_nonneg_left e (show 0≤2*(i:ℝ) by positivity)]

/-- The power at a retained secondary pole still decays quadratically in its
odd index, even though the angular variable and cutoff both move. -/
theorem retained_power_decay {m i n : ℕ} {s : ℝ} (hm : 10≤m) (hi : 1 ≤ i)
    (hn : 256≤n) (hs : 0≤s) (hsn : s≤3*Real.sqrt n)
    (hr : Real.exp (-(1/(2*((m:ℝ)+1)))) ≤ ‖pole s 0‖/‖pole s (-(i:ℤ))‖) :
    (‖pole s 0‖/‖pole s (-(i:ℤ))‖)^(n+1) ≤ Real.exp (-(((2*(i:ℝ)+1)^2-1)/2)) := by
  let r := 2*(i:ℝ)+1
  let R := ‖pole s 0‖
  let U := ‖pole s (-(i:ℤ))‖
  let D := (r^2-1)*Real.pi^2
  let x := D/R^2
  let v := R/U
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have up : 0<U := norm_pos_iff.mpr (pole_ne_zero s _)
  have vp : 0<v := div_pos rp up
  have mp : (10:ℝ)≤m := by exact_mod_cast hm
  have i1 : (1:ℝ)≤ i := by exact_mod_cast hi
  have n256 : (256:ℝ)≤n := by exact_mod_cast hn
  have r3 : 3≤r := by dsimp [r]; linarith only [i1]
  have fpos : 0≤r^2-1 := by nlinarith only [(sq_le_sq₀ (by norm_num) (by linarith : 0≤r)).mpr r3]
  have d0 : 0≤D := mul_nonneg fpos (sq_nonneg _)
  have x0 : 0≤x := div_nonneg d0 (sq_nonneg _)
  have base := (retained_geometry hm hi hr).2.1
  change D*m≤R^2 at base
  have xR : x*R^2 = D := div_mul_cancel₀ _ (pow_ne_zero _ rp.ne')
  have xsmall : x≤1/10 := by
    apply (div_le_iff₀ (sq_pos_of_pos rp)).mpr
    nlinarith only [base,mul_le_mul_of_nonneg_left mp d0]
  have d : U^2=R^2+D := by dsimp [U,R,D,r]; rw [pole_norm_sq,radius_sq]; push_cast; ring
  have unit : (1+x)*v^2=1 := by
    dsimp [v,x]
    rw [div_pow]
    field_simp [up.ne',rp.ne']
    nlinarith only [d]
  have logeq := congrArg Real.log unit
  rw [Real.log_mul (by linarith : 1+x≠0) (pow_ne_zero _ vp.ne'),Real.log_pow,Real.log_one] at logeq
  have lower : (20/21)*x ≤ Real.log (1+x) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg x0)
    apply (le_div_iff₀ (by linarith : 0 < x+2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right xsmall x0]
  have np : (0:ℝ)≤(n:ℝ)+1 := by positivity
  have rr : R^2 ≤ 9*(n:ℝ)+Real.pi^2 := by
    have b := (sq_le_sq₀ hs (by positivity : 0≤3*Real.sqrt n)).mpr hsn
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at b
    change ‖pole s 0‖^2 ≤ _
    rw [radius_sq]
    linarith only [b]
  have p0 : (49:ℝ)/5≤Real.pi^2 := by
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤3.14) Real.pi_pos.le).mpr Real.pi_gt_d2.le
    norm_num at h
    linarith only [h]
  have p1 : Real.pi^2≤10 := ((sq_le_sq₀ Real.pi_pos.le (by norm_num)).mpr Real.pi_lt_d2.le).trans (by norm_num)
  have peak : R^2 ≤ ((n:ℝ)+1)*(20/21)*Real.pi^2 := by
    nlinarith only [rr,mul_le_mul_of_nonneg_left p0 np,p1,n256]
  have agg : r^2-1 ≤ ((n:ℝ)+1)*((20/21)*x) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos rp)).mp
    dsimp [D] at xR
    calc
      (r^2-1)*R^2 ≤ (r^2-1)*(((n:ℝ)+1)*(20/21)*Real.pi^2) := mul_le_mul_of_nonneg_left peak fpos
      _ = ((n:ℝ)+1)*((20/21)*(x*R^2)) := by rw [xR]; ring
      _ = _ := by ring
  have ln := mul_le_mul_of_nonneg_left lower np
  have lg : ((n:ℝ)+1)*Real.log v ≤ -((r^2-1)/2) := by
    have eqc : Real.log (1+x) = -2*Real.log v := by norm_num at logeq; linarith only [logeq]
    rw [eqc] at ln
    linarith only [agg,ln]
  change v^(n+1) ≤ Real.exp (-((r^2-1)/2))
  rw [←Real.exp_log vp,←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  simpa only [Nat.cast_add,Nat.cast_one] using lg

theorem poleAmplitude_ratio_bound (m : ℕ) (s : ℝ) (d : ℤ) :
    ‖poleAmplitude (m+1) s d‖ / ‖poleAmplitude (m+1) s 0‖ ≤
      (‖pole s 0‖/‖pole s d‖)*Real.exp ‖cutoffAtPole m s d-principalP m s‖ := by
  let H := ‖1+(Real.exp (-s):ℂ)‖
  let P := cutoffAtPole m s d
  let Q := principalP m s
  have normH (d : ℤ) : ‖poleAmplitude (m+1) s d‖ = H*Real.exp (-(cutoffAtPole m s d).re)/‖pole s d‖ := by
    simp only [poleAmplitude,H,cutoffAtPole,norm_div,norm_mul,Complex.norm_exp,Complex.neg_re]
  have posh : 0<H := by
    have h : 1+(Real.exp (-s):ℂ) = ((1+Real.exp (-s):ℝ):ℂ) := by simp
    rw [show H = ‖1+(Real.exp (-s):ℂ)‖ from rfl,h,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    positivity
  have rp : 0<‖pole s 0‖ := norm_pos_iff.mpr (pole_ne_zero s 0)
  have up : 0<‖pole s d‖ := norm_pos_iff.mpr (pole_ne_zero s d)
  have c0 : Q.re-P.re ≤ ‖P-Q‖ := by
    have := (neg_le_abs (P-Q).re).trans (Complex.abs_re_le_norm (P-Q))
    simpa only [Complex.sub_re,neg_sub] using this
  rw [normH d,normH 0,cutoffAtPole_zero]
  change (H*Real.exp (-P.re)/_)/(H*Real.exp (-Q.re)/_) ≤ _*Real.exp ‖P-Q‖
  calc
    _ = (‖pole s 0‖/‖pole s d‖)*Real.exp (Q.re-P.re) := by
      rw [Real.exp_sub,Real.exp_neg,Real.exp_neg]
      field_simp [posh.ne',rp.ne',up.ne',Real.exp_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr c0) (div_nonneg rp.le up.le)

/-- The normalized magnitude contributed by a retained secondary pole. -/
theorem retained_secondary_term {m i n : ℕ} {s : ℝ} (hm : 10≤m) (hi : 1 ≤ i)
    (hn : 256≤n) (hs : 0≤s) (hsn : s≤3*Real.sqrt n)
    (hr : Real.exp (-(1/(2*((m:ℝ)+1)))) ≤ ‖pole s 0‖/‖pole s (-(i:ℤ))‖) :
    (‖poleAmplitude (m+1) s (-(i:ℤ))‖/‖poleAmplitude (m+1) s 0‖)*
      (‖pole s 0‖/‖pole s (-(i:ℤ))‖)^n ≤ Real.exp (-2*(i:ℝ)^2) := by
  let v := ‖pole s 0‖/‖pole s (-(i:ℤ))‖
  have vp : 0≤v := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have p := (poleAmplitude_ratio_bound m s (-(i:ℤ))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (retained_cutoff_variation hm hi hs hr)) vp)
  have b := retained_power_decay hm hi hn hs hsn hr
  change v^(n+1) ≤ _ at b
  calc
    _ ≤ (v*Real.exp (2*(i:ℝ)))*v^n := mul_le_mul_of_nonneg_right p (pow_nonneg vp n)
    _ = Real.exp (2*(i:ℝ))*v^(n+1) := by rw [pow_succ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add]; congr 1; ring)

private theorem secondary_gaussian_majorant (i : ℕ) :
    (2*(i:ℝ)+3)*Real.exp (-2*((i:ℝ)+1)^2) ≤ (3*Real.exp (-2))*(1/100:ℝ)^i := by
  have e1 : (27:ℝ)/10≤Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  have e6 := pow_le_pow_left₀ (by norm_num : 0≤(27:ℝ)/10) e1 6
  rw [←Real.exp_nat_mul] at e6; norm_num at e6
  have step : (5/3)*Real.exp (-6) ≤ 1/100 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [e6]
  have fi : 2*(i:ℝ)+3 ≤ 3*(5/3:ℝ)^i := by
    have t := one_add_mul_le_pow (a:=(2/3:ℝ)) (by norm_num) i
    norm_num at t
    linarith only [t]
  have ii : (i:ℝ) ≤ (i:ℝ)^2 := by
    by_cases z : i=0
    · simp [z]
    · have one : (1:ℝ)≤ i := by exact_mod_cast (by omega : 1≤ i)
      nlinarith only [mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr one)]
  have e := Real.exp_le_exp.mpr (by nlinarith only [ii] :
    -2*((i:ℝ)+1)^2 ≤ (-2:ℝ)+(i:ℝ)*(-6))
  rw [Real.exp_add,Real.exp_nat_mul] at e
  calc
    _ ≤ _ := mul_le_mul fi e (Real.exp_pos _).le (by positivity)
    _ = (3*Real.exp (-2))*((5/3)*Real.exp (-6))^i := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step i) (by positivity)

/-- Both a finite retained set and any subcollection of positive secondary
indices satisfy the same weighted total estimate. The factor 2i+3 is the
one needed for the consecutive-degree difference. -/
theorem retained_secondary_sum {m n : ℕ} {s : ℝ} (hm : 10≤m) (hn : 256≤n)
    (hs : 0≤s) (hsn : s≤3*Real.sqrt n) (D : Finset ℕ)
    (hd : ∀ i ∈ D, Real.exp (-(1/(2*((m:ℝ)+1)))) ≤
      ‖pole s 0‖/‖pole s (-((i+1:ℕ):ℤ))‖) :
    ∑ i ∈ D, (2*(i:ℝ)+3)*
      (‖poleAmplitude (m+1) s (-((i+1:ℕ):ℤ))‖/‖poleAmplitude (m+1) s 0‖)*
      (‖pole s 0‖/‖pole s (-((i+1:ℕ):ℤ))‖)^n ≤ 21/50 := by
  have major (i : ℕ) (hi : i ∈ D) := retained_secondary_term hm (show 1 ≤ i+1 by omega)
    hn hs hsn (hd i hi)
  have g := (hasSum_geometric_of_lt_one (r:=(1/100:ℝ)) (by norm_num) (by norm_num)).mul_left
    (3*Real.exp (-2))
  calc
    _ ≤ ∑ i ∈ D, (3*Real.exp (-2))*(1/100:ℝ)^i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      have h := mul_le_mul_of_nonneg_left (major i hi) (show 0≤2*(i:ℝ)+3 by positivity)
      push_cast at h
      exact h.trans (secondary_gaussian_majorant i)
    _ ≤ _ := sum_le_hasSum D (fun i _ => by positivity) g
    _ ≤ _ := by
      have e1 : (27:ℝ)/10≤Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 5
        norm_num [Finset.sum_range_succ,Nat.factorial] at h
        linarith only [h]
      have e2 := pow_le_pow_left₀ (by norm_num : 0≤(27:ℝ)/10) e1 2
      rw [←Real.exp_nat_mul] at e2; norm_num at e2
      rw [Real.exp_neg]
      field_simp
      linarith only [e2]

end LongCycle
