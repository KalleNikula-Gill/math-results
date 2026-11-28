import LongCycle.CubicCircle

noncomputable section
namespace LongCycle
open Complex Filter
open scoped Topology BigOperators NNReal

/-- The inner circle encloses exactly the nearest pair with an explicit
clearance from every pole modulus. -/
theorem cubic_circle_geometry {k : ℕ} (hk : 3≤k) (s : ℝ) :
    let R := ‖pole s 0‖
    let D := cubicScale k s
    let r : ℝ := cubicRadius k s (by omega)
    0<R ∧ 1≤R ∧ 0<D ∧ 0<R/D ∧ R/D≤1 ∧ 0<r ∧
    (∀ d : ℤ, d∈({0,1}:Finset ℤ) ↔ ‖pole s d‖ < r) ∧
    ∀ d : ℤ, R/D ≤ |r-‖pole s d‖| := by
  let R := ‖pole s 0‖
  let D := cubicScale k s
  let δ := R/D
  let r : ℝ := cubicRadius k s (by omega)
  have rk : (3:ℝ)≤k := by exact_mod_cast hk
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have rr : R^2=s^2+Real.pi^2 := radius_sq s
  have R1 : 1≤R := by nlinarith only [rr,sq_nonneg s,Real.pi_gt_three,rp,sq_nonneg (Real.pi-3)]
  have dk : 3≤D := by dsimp [D,cubicScale]; nlinarith only [sq_nonneg (‖pole s 0‖),rk]
  have dp : 0<D := by linarith
  have del : 0<δ := div_pos rp dp
  have d1 : δ≤1 := by
    apply (div_le_one dp).2
    change R≤(k:ℝ)+R^2/12
    nlinarith only [sq_nonneg (R-6),rk]
  have re : r = R+δ := by dsimp [r,cubicRadius,R,δ,D]; ring
  have rpos : 0<r := by linarith
  have rd : R*δ ≤ 12 := by
    dsimp only [δ]; rw [←mul_div_assoc,div_le_iff₀ dp]
    change R*R ≤ 12*((k:ℝ)+R^2/12)
    nlinarith only [rk]
  have sep : r+δ ≤ ‖pole s (-1)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    have p3 : ‖pole s (-1)‖^2=s^2+9*Real.pi^2 := by simp [pole_norm_sq]; ring
    nlinarith only [p3,rr,re,sq_nonneg (Real.pi-3),Real.pi_gt_three,rd,
      (sq_le_sq₀ del.le (by norm_num)).2 d1,congrArg (fun a : ℝ => (a+δ)^2) re]
  have eql : ‖pole s 1‖=R := by rw [pole_conjugate]; simp [R]
  refine ⟨rp,R1,dp,del,d1,rpos,?_,?_⟩
  · intro d
    by_cases z : d=0
    · subst d; simp only [Finset.mem_insert_self,true_iff]; change R<r; linarith
    by_cases one : d=1
    · subst d; rw [eql]; simp only [Finset.mem_insert,Finset.mem_singleton,or_true,true_iff]; linarith
    have le := sep.trans (nonprincipal_distance s z one)
    simp only [Finset.mem_insert,Finset.mem_singleton,z,one,false_or,false_iff,not_lt]
    linarith only [le,del]
  · intro d
    by_cases z : d=0
    · subst d; change δ≤|r-R|; rw [abs_of_nonneg (by linarith)]; linarith
    by_cases o : d=1
    · subst d; rw [eql]; change δ≤|r-R|; rw [abs_of_nonneg (by linarith)]; linarith
    have le := sep.trans (nonprincipal_distance s z o)
    change δ≤|r-‖pole s d‖|
    rw [abs_of_nonpos (by linarith)]
    linarith only [le]

private theorem cubic_denominator {s : ℝ} {δ : ℝ} (hd : δ≤1) {z : ℂ}
    (avoid : ∀ d, δ≤‖z-pole s d‖) : δ/2 ≤ ‖1+Complex.exp (z-s)‖ := by
  let v : ℂ := -(1+Complex.exp (z-s))
  have ve : 1+v = -Complex.exp (z-s) := by dsimp [v]; ring
  have nz : 1+v ≠ 0 := by rw [ve]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)
  by_contra! bad
  have vsmall : ‖v‖ < δ/2 := by simpa only [v,norm_neg] using bad
  have logsmall := Complex.norm_log_one_add_half_le_self (show ‖v‖ ≤ 1/2 by linarith)
  let w := Complex.log (1+v)
  have poleHit : 1+Complex.exp ((z-w)-s)=0 := by
    rw [show (z-w)-s=(z-s)-w by ring,Complex.exp_sub,show Complex.exp w = _ from Complex.exp_log nz,
      ve,div_neg,div_self (Complex.exp_ne_zero _)]
    ring
  obtain ⟨d,eq⟩ := (denominator_zero_iff s (z-w)).mp poleHit
  have contra := avoid d
  rw [←eq,sub_sub_cancel] at contra
  linarith only [contra,logsmall,vsmall,norm_nonneg v]

/-- Quantitative exponential decay on the short contour, after absorbing
the polynomial and the Cauchy and phase normalizations. -/
private theorem cubic_attenuation {K D R : ℝ} {n : ℕ} (hK : 50≤K)
    (dp : 0<D) (rpos : 0<R) (ru : R≤21/10*K) (du : D+1≤2/5*K^2)
    (nn : 64*K^3 ≤ n) :
    8*D*R*Real.exp (64*K) * (1+1/D)⁻¹^n ≤ 1 := by
  let factor := 1+1/D
  have lp : 0<factor := by dsimp [factor]; positivity
  have d1 : 0<D+1 := by linarith
  have lbound : 1/(D+1) ≤ Real.log factor := by
    have l := Real.one_sub_inv_le_log_of_pos lp
    apply le_trans _ l
    dsimp [factor]; field_simp
    linarith
  have nde : 160*K ≤ (n:ℝ)*Real.log factor := by
    have h' : 160*K ≤ (n:ℝ)/(D+1) := by
      rw [le_div_iff₀ d1]
      nlinarith only [nn,mul_le_mul_of_nonneg_left du (show 0≤K by linarith)]
    exact h'.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left lbound (Nat.cast_nonneg n))
  have preBound : 8*D*R ≤ Real.exp (96*K) := by
    have big := Real.pow_div_factorial_le_exp (x:=96*K) (by linarith) 3
    norm_num [Nat.factorial] at big
    have dr := mul_le_mul (show D≤2/5*K^2 by linarith) ru rpos.le (by positivity)
    nlinarith only [big,dr,pow_nonneg (show 0≤K by linarith) 3]
  have grow := Real.exp_le_exp.mpr (show 96*K+64*K ≤ (n:ℝ)*Real.log factor by linarith only [nde])
  have pp : 0<Real.exp (64*K) := Real.exp_pos _
  change 8*D*R*Real.exp (64*K)*factor⁻¹^n ≤ 1
  rw [inv_pow,←div_eq_mul_inv,div_le_one (pow_pos lp n)]
  calc
    _ ≤ Real.exp (96*K)*Real.exp (64*K) := mul_le_mul_of_nonneg_right preBound pp.le
    _ ≤ _ := by simpa [Real.exp_add,Real.exp_nat_mul,Real.exp_log lp] using grow

/-- A universal effective middle-region estimate, including zero, throughout
the original square-root band with explicit cubic degree threshold. -/
theorem cubic_middle_errors {m n : ℕ} (hm : 2≤m)
    (hn : 64*(max (m+1) 50)^3 ≤ n) {s : ℝ} (hs : 0≤s) (sz : s≤3*Real.sqrt n) :
    HalfAngularErrors n m s := by
  let k := m+1
  let K : ℝ := max (k:ℝ) 50
  have k3 : 3≤k := by dsimp [k]; omega
  have kr : (3:ℝ) ≤ k := by exact_mod_cast k3
  have kK : (k:ℝ) ≤ K := le_max_left .. 
  have K50 : 50 ≤ K := le_max_right ..
  have kp : 0<K := by linarith
  have nn : 64*K^3 ≤ (n:ℝ) := by
    dsimp only [K,k]; exact_mod_cast hn
  have n0 : 256≤n := by
    have lo := Nat.le_max_right (m+1) 50
    have tt := Nat.pow_le_pow_left lo 3
    omega
  by_cases shi : 2*K ≤ s
  · apply uniform_high_coordinate_middle_three (by omega) n0 (by linarith only [shi,K50])
    · change 2*(k:ℝ)≤s; linarith only [shi,kK]
    · exact sz
  let R := ‖pole s 0‖
  let D := cubicScale k s
  let δ := R/D
  let r := cubicRadius k s (by omega)
  let M := 32*K
  let factor := 1+1/D
  let θ := principalAngle s
  let φ := principalPhase n m s
  let y := Real.sin θ
  let c := Real.cos θ
  let H := 2*‖poleAmplitude k s 0‖
  let Z (j : ℕ) := (angularValue j k s:ℂ)
  let Q (j : ℕ) := principalContribution j m s
  let B := 4*D/R*Real.exp M
  obtain ⟨rp,R1,dp,δp,δ1,rp',ins,clear⟩ := cubic_circle_geometry k3 s
  change 0<R at rp
  change 0<D at dp
  change 0<δ at δp
  change 0<(r:ℝ) at rp'
  have ru : R ≤ 21/10*K := by
    apply (sq_le_sq₀ rp.le (by positivity)).mp
    dsimp [R]; rw [radius_sq]
    have pi2 := (sq_le_sq₀ Real.pi_pos.le (by norm_num)).2 Real.pi_lt_four.le
    nlinarith only [(sq_le_sq₀ hs (by positivity)).2 (le_of_not_ge shi),pi2,
      (sq_le_sq₀ (by norm_num) kp.le).2 K50]
  have du : D+1 ≤ 2/5*K^2 := by
    change (k:ℝ)+R^2/12+1 ≤ _
    nlinarith only [kK,(sq_le_sq₀ rp.le (by positivity)).2 ru,
      mul_nonneg kp.le (sub_nonneg.mpr K50),K50]
  have bern := cubic_attenuation K50 dp rp ru du nn
  have pm (z : ℂ) (hz : ‖z‖≤r) :
      ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ M := by
    apply (cubic_polynomial_bound (k:=k) (by omega) hs hz).trans
    change 6*(k:ℝ)+12*R ≤ 32*K
    linarith only [kK,ru,kp]
  have p0 := pm _ ((ins 0).1 (by simp)).le
  let P := ((truncatedCycles k s).map Complex.ofRealHom).eval (pole s 0)
  have coeff : ‖(1+(Real.exp (-s):ℂ))‖ = 1+Real.exp (-s) := by
    rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have height : 2*Real.exp (-M) ≤ R*H := by
    have fl : Real.exp (-M) ≤ Real.exp (-P.re) :=
      Real.exp_le_exp.mpr (neg_le_neg ((Complex.re_le_norm P).trans p0))
    have id : R*H = 2*((1+Real.exp (-s))*Real.exp (-P.re)) := by
      change R*(2*‖(1+(Real.exp (-s):ℂ))*Complex.exp (-P)/pole s 0‖) = _
      rw [norm_div,norm_mul,coeff,Complex.norm_exp,Complex.neg_re]
      change R*(2*(_/R))=_
      field_simp
    rw [id]
    nlinarith only [fl,mul_nonneg (Real.exp_nonneg (-s)) (Real.exp_nonneg (-P.re))]
  have bpos : 0<B := by dsimp [B]; positivity
  have fp : 0<factor := by dsimp [factor]; positivity
  have finv : factor⁻¹≤1 := (inv_le_one₀ fp).2 (by dsimp [factor]; linarith [one_div_pos.mpr dp])
  have raw (j : ℕ) : ‖Z j-Q j‖ ≤ B*factor⁻¹^j := by
    have hc := angular_finite_pole_cauchy (k:=k) (by omega) s ({0,1}:Finset ℤ) r rp' ins
      (fun d e => by have h := clear d; rw [e,sub_self,abs_zero] at h; exact δp.not_ge h)
      (M:=B) (by
        intro z hz
        have avoid := cubic_denominator δ1 (z:=z) (fun d => by
          have h := clear d
          change δ ≤ |(r:ℝ)-‖pole s d‖| at h; rw [←hz] at h
          exact h.trans (abs_norm_sub_norm_le ..))
        let pz := ((truncatedCycles k s).map Complex.ofRealHom).eval z
        have ep : ‖Complex.exp (-pz)‖ ≤ Real.exp M := by
          apply (Complex.norm_exp_le_exp_norm _).trans; rw [norm_neg]; exact Real.exp_le_exp.mpr (pm _ hz.le)
        have a2 : ‖(1+(Real.exp (-s):ℂ))‖ ≤ 2 := by
          rw [coeff]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)]
        change ‖(1+(Real.exp (-s):ℂ))*Complex.exp (-pz)/(1+Complex.exp (z-s))‖ ≤ B
        rw [norm_div,norm_mul,div_le_iff₀ (by linarith : 0<‖1+Complex.exp (z-s)‖)]
        apply (mul_le_mul a2 ep (norm_nonneg _) (by norm_num)).trans
        apply le_trans _ (mul_le_mul_of_nonneg_left avoid bpos.le)
        change 2*Real.exp M ≤ (4*D/R*Real.exp M)*(R/D/2)
        field_simp
        norm_num) j
    have re : R/(r:ℝ) = factor⁻¹ := by
      change R/(R*factor)=factor⁻¹; field_simp
    change ‖(angularValue j k s:ℂ)-_‖ ≤ B*(R/(r:ℝ))^j at hc
    rw [re] at hc
    simpa only [Finset.sum_insert (by decide : (0:ℤ)∉({1}:Finset ℤ)),Finset.sum_singleton,
      Q,Z,principalContribution,k] using hc
  let b := B*factor⁻¹^n
  have y0 : 0<y := sin_principalAngle_pos s
  have hp : 0<H := mul_pos (by norm_num) (norm_pos_iff.mpr (poleAmplitude_ne_zero k s 0))
  have ry : R*y = Real.pi := by
    rw [show y = Real.sin (pole s 0).arg from congrArg Real.sin (principalAngle_arg hs),
      Complex.norm_mul_sin_arg]; simp [pole]
  have big : 4*b*R^2*Real.exp M ≤ 2 := by
    have eq : 4*b*R^2*Real.exp M =
        2*(8*D*R*Real.exp (64*K)*factor⁻¹^n) := by
      dsimp only [b,B,M]
      rw [show 64*K=32*K+32*K by ring,Real.exp_add]
      field_simp
      ring
    rw [eq]; linarith only [bern]
  have bsmall : b ≤ H*y/4 := by
    have rhs : 2 ≤ H*y*R^2*Real.exp M := by
      have ht := mul_le_mul_of_nonneg_right height (Real.exp_nonneg M)
      rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at ht
      have t := mul_le_mul_of_nonneg_right ht Real.pi_pos.le
      calc
        _ ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
        _ ≤ R*H*Real.exp M*Real.pi := t
        _ = _ := by rw [←ry]; ring
    apply le_of_mul_le_mul_right (a:=R^2*Real.exp M) _ (by positivity)
    linarith only [big,rhs]
  have errN := raw n
  have errS : ‖Z (n+1)-Q (n+1)‖ ≤ b := (raw (n+1)).trans (by
    change B*factor⁻¹^(n+1) ≤ B*factor⁻¹^n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (inv_nonneg.mpr fp.le) finv (Nat.le_succ n)) bpos.le)
  change ‖Z n-Q n‖ ≤ b at errN
  have v : ‖Z n-Q n‖ ≤ H/2 := by
    nlinarith only [errN,bsmall,mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hp.le,hp]
  have w : ‖(Z (n+1)-(c:ℂ)*Z n)-(Q (n+1)-(c:ℂ)*Q n)‖ ≤ H*y/2 := by
    have cabs : ‖(c:ℂ)‖ ≤ 1 := by simpa using Real.abs_cos_le_one θ
    calc
      _ = ‖(Z (n+1)-Q (n+1))+ (-(c:ℂ))*(Z n-Q n)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le ..).trans (by
        rw [norm_mul,norm_neg]
        nlinarith only [errS,(mul_le_of_le_one_left (norm_nonneg _) cabs).trans errN,bsmall])
  have cosid : Q n = ((H*Real.cos φ : ℝ):ℂ) := principalContribution_cos n m s hs
  have sinid : Q (n+1)-(c:ℂ)*Q n = ((-H*y*Real.sin φ:ℝ):ℂ) := by
    convert principalContribution_difference n m s hs using 1
    dsimp only [H,θ,y,φ,k]; norm_num
  rw [cosid] at v
  rw [sinid] at w
  change ‖(angularValue n k s:ℂ)-↑(H*Real.cos φ)‖ ≤ H/2 at v
  change ‖((angularValue (n+1) k s:ℂ)-(c:ℂ)*(angularValue n k s:ℂ))-↑(-H*y*Real.sin φ)‖ ≤ H*y/2 at w
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at v
  rw [←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at w
  constructor
  · change |angularValue n k s/H-Real.cos φ| ≤ 1/2
    rw [show angularValue n k s/H-Real.cos φ = (angularValue n k s-H*Real.cos φ)/H by field_simp,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [v]
  · change |(angularValue (n+1) k s-c*angularValue n k s)/(H*y)+Real.sin φ| ≤ 1/2
    have den := mul_pos hp y0
    rw [show (angularValue (n+1) k s-c*angularValue n k s)/(H*y)+Real.sin φ =
        ((angularValue (n+1) k s-c*angularValue n k s)-(-H*y*Real.sin φ))/(H*y) by field_simp; ring,
      abs_div,abs_of_pos den,div_le_iff₀ den]
    linarith only [w]

end LongCycle
