import LongCycle.MovingCircle
import LongCycle.TwoCycleErrors
import LongCycle.PhaseAssembly
import LongCycle.CompactPhase

noncomputable section
namespace LongCycle
open Complex Filter
open scoped BigOperators Topology

private theorem bounded_amplitude {k : ℕ} {s : ℝ} (hs : 100≤s)
    (hp : ∀ z : ℂ, ‖z‖ ≤ movingRadius s →
      ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ Real.log 2) :
    let D := interiorPoles s (movingRadius s)
    let R := ‖pole s 0‖
    let H := 2*‖poleAmplitude k s 0‖
    0 ∈ D ∧ 1 ∈ D ∧ 1 ≤ R*H ∧ ∀ d ∈ D, ‖poleAmplitude k s d‖ ≤ 2*H := by
  let D := interiorPoles s (movingRadius s)
  let R := ‖pole s 0‖
  let A := 1+Real.exp (-s)
  have rp : 0 < R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have Ap : 1 ≤ A := by dsimp [A]; linarith [Real.exp_pos (-s)]
  have h0 : 0 ∈ D := by
    apply (mem_interiorPoles ..).2
    have w := (moving_radius_geometry hs).1
    change 11/10 * R ≤ _ at w
    change R < _
    linarith
  have h1 : 1 ∈ D := by
    apply (mem_interiorPoles ..).2
    rw [pole_conjugate,RCLike.norm_conj]
    exact (mem_interiorPoles ..).1 h0
  have ab (d : ℤ) (hd : d ∈ D) :
      A/2 ≤ ‖poleAmplitude k s d‖ * ‖pole s d‖ ∧
        ‖poleAmplitude k s d‖ * ‖pole s d‖ ≤ 2*A := by
    let P := ((truncatedCycles k s).map Complex.ofRealHom).eval (pole s d)
    have small := hp _ ((mem_interiorPoles ..).1 hd).le
    have q : |P.re| ≤ Real.log 2 := (Complex.abs_re_le_norm P).trans small
    have ex : 1/2 ≤ Real.exp (-P.re) ∧ Real.exp (-P.re) ≤ 2 := by
      constructor
      · rw [one_div,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_neg]
        exact Real.exp_le_exp.mpr (neg_le_neg (abs_le.mp q).2)
      · rw [←Real.exp_log (by norm_num : (0:ℝ)<2)]
        exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp q).1])
    have nn := (norm_pos_iff.mpr (pole_ne_zero s d)).ne'
    have eq : ‖poleAmplitude k s d‖ * ‖pole s d‖ = A*Real.exp (-P.re) := by
      change ‖(1+(Real.exp (-s):ℂ))*Complex.exp (-P)/pole s d‖ * ‖pole s d‖ = _
      rw [show (1+(Real.exp (-s):ℂ))=(A:ℂ) by simp [A],norm_div,norm_mul,div_mul_cancel₀ _ nn,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith),Complex.norm_exp,Complex.neg_re]
    change A/2 ≤ ‖poleAmplitude k s d‖ * ‖pole s d‖ ∧ _
    rw [eq]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left ex.1 (show 0≤A by linarith),
      mul_le_mul_of_nonneg_left ex.2 (show 0≤A by linarith)]
  have lo := (ab 0 h0).1
  change A/2 ≤ ‖poleAmplitude k s 0‖ * R at lo
  refine ⟨h0,h1,by change 1≤R*(2*_) ; nlinarith only [Ap,lo],?_⟩
  intro d hd
  have hi := (ab d hd).2
  have le := mul_le_mul_of_nonneg_left (nearest_pole s d) (norm_nonneg (poleAmplitude k s d))
  change ‖poleAmplitude k s d‖*R ≤ _ at le
  apply le_of_mul_le_mul_right (a:=R) _ rp
  nlinarith only [le,hi,lo]

private theorem moving_shell_scale {n : ℕ} (hn : 256 ≤ n) {s : ℝ} (hs : 0≤s)
    (ht : s ≤ 3 * Real.sqrt n) : ‖pole s 0‖^2 ≤ (76/43)*(4*n/7:ℕ)*Real.pi^2 := by
  have nn : (256:ℝ) ≤ n := by exact_mod_cast hn
  have s2 := (sq_le_sq₀ hs (by positivity)).2 ht
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at s2
  have floor : 4*n≤7*(4*n/7)+6 := by omega
  have fl : 4*(n:ℝ) ≤ 7*((4*n/7:ℕ):ℝ)+6 := by exact_mod_cast floor
  have qu : 85 ≤ ((4*n/7:ℕ):ℝ) := by exact_mod_cast (by omega : 85≤4*n/7)
  have pi2 : 49/5 ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_d2,sq_nonneg (Real.pi-3.14)]
  rw [radius_sq]
  nlinarith only [nn,s2,fl,qu,mul_nonneg (sub_nonneg.mpr pi2)
    (show 0≤(76/43:ℝ)*(4*n/7:ℕ)-1 by linarith)]

/-- The two errors contributed by all retained secondary poles, simultaneously
throughout the square-root band and after centering at cos θ. -/
private theorem moving_secondary {k n : ℕ} (hk : 2 ≤ k) (hn : 256≤n) {s : ℝ} (hs : 0≤s)
    (sz : s≤3*Real.sqrt n) (D : Finset ℤ) (h0 : 0∈D) (h1 : 1∈D)
    (ampl : ∀ d ∈ D, ‖poleAmplitude k s d‖ ≤ 4*‖poleAmplitude k s 0‖) :
    let sum (m : ℕ) := ∑ d ∈ D, poleAmplitude k s d * poleMultiplier s d^m
    let Q (m : ℕ) := principalContribution m (k-1) s
    let H := 2*‖poleAmplitude k s 0‖
    let θ := principalAngle s
    ‖sum n-Q n‖ ≤ H/8 ∧
      ‖(sum (n+1) - (Real.cos θ:ℂ)*sum n) - (Q (n+1)-(Real.cos θ:ℂ)*Q n)‖ ≤ H*Real.sin θ/3 := by
  let u := poleMultiplier s
  let A := poleAmplitude k s
  let θ := principalAngle s
  let y := Real.sin θ
  let c := Real.cos θ
  let H := 2*‖A 0‖
  have yp : 0 < y := sin_principalAngle_pos s
  have hp : 0 < H := mul_pos (by norm_num) (norm_pos_iff.mpr (poleAmplitude_ne_zero k s 0))
  let F (d : ℤ) := if d∈D then A d*u d^n else 0
  let G (d : ℤ) := F d*(u d-(c:ℂ))
  let L := 2*H*(1/5)
  have lp : 0 ≤ L := by dsimp [L]; positivity
  let q := 4*n/7
  have hr := moving_shell_scale hn hs sz
  obtain ⟨⟨se,be⟩,⟨sf,bf⟩⟩ := two_cycle_majorant_sums
  have major (j : ℕ) (d : ℤ) (hd : d=((j+1:ℕ):ℤ)+1 ∨ d = -((j+1:ℕ):ℤ)) :
      ‖F d‖ ≤ L*secondaryMajorant j ∧ ‖G d‖ ≤ y*L*weightedSecondaryMajorant j := by
    have h := two_cycle_secondary_majorant (show 86 ≤ q by dsimp [q]; omega) hr j
    have mag : ‖u d‖^q ≤ secondaryMajorant j := by
      rcases hd with rfl|rfl
      · exact h
      · dsimp only [u]; rwa [transition_norm_symm]
    have hi : secondaryMajorant j ≤ 1/9 := by
      unfold secondaryMajorant
      split
      · norm_num
      · have lo : 1 ≤ ((j:ℝ)+1)^4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
        rw [div_le_iff₀ (by positivity)]
        linarith only [lo]
    have leftover : ‖u d‖^(n-q) ≤ 1/5 := by
      apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by norm_num)
      rw [←pow_mul]
      apply (pow_le_pow_of_le_one (norm_nonneg _) (transition_unit_norm s d)
        (show q*3 ≤ (n-q)*4 by dsimp [q]; omega)).trans
      rw [pow_mul]
      apply (pow_le_pow_left₀ (by positivity) (mag.trans hi) 3).trans
      norm_num
    have p2 : ‖u d‖^n ≤ (1/5)*secondaryMajorant j := by
      calc
        _ = ‖u d‖^(n-q)*‖u d‖^q := by
          rw [←pow_add, Nat.sub_add_cancel (show q≤n by dsimp [q]; omega)]
        _ ≤ _ := mul_le_mul leftover mag (by positivity) (by norm_num)
    have ff : ‖F d‖ ≤ L*secondaryMajorant j := by
      dsimp only [F]
      split_ifs with m
      · rw [norm_mul,norm_pow]
        apply (mul_le_mul (ampl d m) p2 (by positivity) (by positivity)).trans
        dsimp [L,H,A]; linarith
      · rw [norm_zero]; exact mul_nonneg lp (secondaryMajorant_pos _).le
    have fr : |1-2*(d:ℝ)| = 2*((j:ℝ)+1)+1 := by
      rcases hd with rfl|rfl
      · push_cast; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) j])]; ring
      · push_cast; rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])]; ring
    have arg := poleMultiplier_angle_bound hs d
    rw [fr] at arg
    refine ⟨ff,?_⟩
    dsimp only [G]
    rw [norm_mul]
    apply (mul_le_mul ff arg (norm_nonneg _) (mul_nonneg lp (secondaryMajorant_pos _).le)).trans
    dsimp [weightedSecondaryMajorant,y,θ]
    ring_nf
    exact le_rfl
  have f := (tsum_secondary_comparison (F:=F) (se.mul_left L)
    (fun j => ⟨(major j _ (Or.inl rfl)).1,(major j _ (Or.inr rfl)).1⟩)).2
  have g := (tsum_secondary_comparison (F:=G) (sf.mul_left (y*L))
    (fun j => ⟨(major j _ (Or.inl rfl)).2,(major j _ (Or.inr rfl)).2⟩)).2
  have tsumF : (∑' d, F d) = ∑ d ∈ D, A d * u d^n := by
    rw [tsum_eq_sum (s:=D) (f:=F) (fun d hd => by simp [F,hd])]
    apply Finset.sum_congr rfl
    intro d hd
    simp [F,hd]
  have tsumG : (∑' d, G d) = (∑ d ∈ D, A d*u d^(n+1))-(c:ℂ)*∑ d ∈ D,A d*u d^n := by
    rw [tsum_eq_sum (s:=D) (f:=G) (fun d hd => by simp [G,F,hd]),Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    simp [G,F,hd,pow_succ]
    ring
  have pc (m : ℕ) : principalContribution m (k-1) s = A 0*u 0^m + A 1*u 1^m := by
    simp only [principalContribution,show k-1+1=k by omega,u,A,poleMultiplier]
  rw [tsumF,tsum_mul_left] at f
  rw [tsumG,tsum_mul_left] at g
  have pn : F 0+F 1 = principalContribution n (k-1) s := by simp [F,h0,h1,pc]
  have gn : G 0+G 1 = principalContribution (n+1) (k-1) s-(c:ℂ)*principalContribution n (k-1) s := by
    simp [G,F,h0,h1,pc,pow_succ]
    ring
  rw [pn] at f
  rw [gn] at g
  constructor
  · apply f.trans
    dsimp only [L]
    nlinarith only [mul_le_mul_of_nonneg_left be hp.le,hp]
  · apply g.trans
    change 2*(y*L*_) ≤ H*y/3
    dsimp only [L]
    nlinarith only [mul_le_mul_of_nonneg_left bf (mul_nonneg hp.le yp.le),mul_nonneg hp.le yp.le]

private theorem scaled_phase_of_angular {m n : ℕ} {s : ℝ}
    (hv : |angularValue n (m+1) s/(2*‖poleAmplitude (m+1) s 0‖) - Real.cos (principalPhase n m s)| ≤ 1/2)
    (hw : |(angularValue (n+1) (m+1) s-Real.cos (principalAngle s)*angularValue n (m+1) s)/
        ((2*‖poleAmplitude (m+1) s 0‖)*Real.sin (principalAngle s))+Real.sin (principalPhase n m s)| ≤ 1/2) :
    PhaseBoundsAt n (m+1) s (principalPhase n m s) := by
  let R := ‖pole s 0‖
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  let a (j : ℕ) := R^j/(j.factorial:ℝ)
  have pos (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have eq (j : ℕ) : a j*scaledValue j (m+1) s = angularValue j (m+1) s := by
    dsimp [a,R,angularValue]; ring
  refine ⟨a n,a (n+1),2*‖poleAmplitude (m+1) s 0‖,principalAngle s,1/2,1/2,pos _,pos _,mul_pos (by norm_num)
    (norm_pos_iff.mpr (poleAmplitude_ne_zero (m+1) s 0)),sin_principalAngle_pos s,?_,?_,by norm_num⟩
  · rwa [eq]
  · rwa [eq,eq]

/-- Explicit half-unit normalized errors at the principal phase, for the two genuine rows. -/
def HalfAngularErrors (n m : ℕ) (s : ℝ) : Prop :=
  let H := 2*‖poleAmplitude (m+1) s 0‖
  let θ := principalAngle s
  let φ := principalPhase n m s
  |angularValue n (m+1) s/H - Real.cos φ| ≤ 1/2 ∧
  |(angularValue (n+1) (m+1) s-Real.cos θ*angularValue n (m+1) s)/(H*Real.sin θ)+Real.sin φ| ≤ 1/2

/-- The simultaneous angular errors imply the phase inequalities used by root assembly. -/
theorem phaseBounds_of_halfAngularErrors {n m : ℕ} {s : ℝ} (h : HalfAngularErrors n m s) :
    PhaseBoundsAt n (m+1) s (principalPhase n m s) :=
  scaled_phase_of_angular h.1 h.2

private theorem moving_degrees {n : ℕ} (hn : 256≤n) :
    120*((n:ℝ)*(10/11)^n)<1/16 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have nn : 256 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [Nat.cast_succ,pow_succ]
    apply lt_of_le_of_lt _ ih
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)-10 by linarith)
      (pow_nonneg (by norm_num : (0:ℝ)≤10/11) n)]

/-- Finite-degree phase error estimate, uniform in the degree, cutoff, and
coordinate when the truncated polynomial is bounded on the explicit disk. -/
theorem moving_phase_of_small_three {m n : ℕ} (hm : 1≤m) (hn : 256≤n) {s : ℝ}
    (hs : 100≤s) (sz : s≤3*Real.sqrt n)
    (ph : ∀ z : ℂ, ‖z‖ ≤ movingRadius s →
      ‖((truncatedCycles (m+1) s).map Complex.ofRealHom).eval z‖ ≤ Real.log 2) :
    HalfAngularErrors n m s := by
  let k := m+1
  have hk : 2≤k := by dsimp [k]; omega
  have nlarge := moving_degrees hn
  have raw := moving_cauchy_of_small hk hs ph
  let R := ‖pole s 0‖
  let H := 2*‖poleAmplitude k s 0‖
  let θ := principalAngle s
  let y := Real.sin θ
  let c := Real.cos θ
  let φ := principalPhase n m s
  let D := interiorPoles s (movingRadius s)
  let U (j : ℕ) := ∑ d ∈ D, poleAmplitude k s d * poleMultiplier s d ^ j
  let Q (j : ℕ) := principalContribution j m s
  let Z (j : ℕ) := (angularValue j k s : ℂ)
  let b := 12*(10/11:ℝ)^n
  have sp : 0≤s := by linarith
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have hp : 0<H := mul_pos (by norm_num) (norm_pos_iff.mpr (poleAmplitude_ne_zero k s 0))
  have yp : 0<y := sin_principalAngle_pos s
  have cy : ‖(c:ℂ)‖ ≤ 1 := by simpa using Real.abs_cos_le_one θ
  have y1 : y ≤ 1 := Real.sin_le_one θ
  obtain ⟨d0,d1,hrh,ampl⟩ := bounded_amplitude hs ph
  have ap (d : ℤ) (hd : d∈D) : ‖poleAmplitude k s d‖ ≤ 4*‖poleAmplitude k s 0‖ := by
    convert ampl d hd using 1; ring
  have shell := moving_secondary hk hn sp sz D d0 d1 ap
  have kk : k-1 = m := by simp [k]
  rw [kk] at shell
  change ‖U n-Q n‖ ≤ H/8 ∧ ‖(U (n+1)-(c:ℂ)*U n)-(Q (n+1)-(c:ℂ)*Q n)‖ ≤ H*y/3 at shell
  have ry : R*y = Real.pi := by
    rw [show y = Real.sin (pole s 0).arg from congrArg Real.sin (principalAngle_arg sp),
      Complex.norm_mul_sin_arg]
    simp [pole]
  change 1 ≤ R*H at hrh
  have rr : R^2 ≤ 10*(n:ℝ) := by
    have s2 := (sq_le_sq₀ sp (by positivity)).2 sz
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at s2
    have nle : 256 ≤ (n:ℝ) := by exact_mod_cast hn
    have pi2 := (sq_le_sq₀ Real.pi_pos.le (by norm_num)).2 Real.pi_lt_four.le
    dsimp [R]; rw [radius_sq]; nlinarith only [s2,nle,pi2]
  have small : b ≤ H*y/16 := by
    apply le_of_mul_le_mul_right (a:=R^2) _ (sq_pos_of_pos rp)
    have hyR : 1 ≤ H*y*R^2 := by
      calc 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
           _ ≤ (R*H)*Real.pi := by simpa using mul_le_mul_of_nonneg_right hrh Real.pi_pos.le
           _ = _ := by rw [←ry]; ring
    dsimp only [b]
    nlinarith only [nlarge,mul_le_mul_of_nonneg_right rr
      (by positivity : 0≤(10/11:ℝ)^n),hyR]
  have raw0 : ‖Z n-U n‖ ≤ b := raw n
  have raw1 : ‖Z (n+1)-U (n+1)‖ ≤ b := (raw (n+1)).trans (by
    dsimp only [b]; rw [pow_succ]; nlinarith only [pow_nonneg (by norm_num : (0:ℝ)≤10/11) n])
  have v : ‖Z n-Q n‖ ≤ H/2 := by
    calc
      _ = ‖(Z n-U n)+(U n-Q n)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le ..).trans (by
        nlinarith only [raw0,shell.1,small,hp,(mul_le_mul_of_nonneg_left y1 hp.le)])
  have w : ‖(Z (n+1)-(c:ℂ)*Z n)-(Q (n+1)-(c:ℂ)*Q n)‖ ≤ H*y/2 := by
    let e1 := Z (n+1)-U (n+1)
    let e0 := (-(c:ℂ))*(Z n-U n)
    let g := (U (n+1)-(c:ℂ)*U n)-(Q (n+1)-(c:ℂ)*Q n)
    have ee : ‖e0‖ ≤ b := by
      dsimp [e0]; rw [norm_mul,norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) cy).trans raw0
    calc
      _ = ‖e1+e0+g‖ := by congr 1; dsimp only [e1,e0,g]; ring
      _ ≤ _ := (norm_add_le ..).trans (by
        change ‖e1+e0‖+‖g‖≤H*y/2
        have g0 : ‖g‖ ≤ H*y/3 := shell.2
        have e : ‖e1‖ ≤ b := raw1
        nlinarith only [e,ee,g0,small,mul_nonneg hp.le yp.le,norm_add_le e1 e0])
  have cosid : Q n = ((H*Real.cos φ : ℝ):ℂ) := principalContribution_cos n m s sp
  have sinid : Q (n+1)-(c:ℂ)*Q n = ((-H*y*Real.sin φ:ℝ):ℂ) := by
    convert principalContribution_difference n m s sp using 1
    dsimp only [H,θ,y,φ,k]
    norm_num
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
    have den := mul_pos hp yp
    rw [show (angularValue (n+1) k s-c*angularValue n k s)/(H*y)+Real.sin φ =
        ((angularValue (n+1) k s-c*angularValue n k s)-(-H*y*Real.sin φ))/(H*y) by field_simp; ring,
      abs_div,abs_of_pos den,div_le_iff₀ den]
    linarith only [w]

/-- Uniformity on the unbounded part of the square-root band. The threshold
in s depends on the fixed cutoff, independently of the degree. -/
theorem moving_phase_comparison_three {m : ℕ} (hm : 1≤m) :
    ∃ S : ℝ, 100 ≤ S ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℝ, S ≤ s → s ≤ 3*Real.sqrt n →
        HalfAngularErrors n m s := by
  obtain ⟨S,hs⟩ := eventually_atTop.1
    (small_polynomial_moving_circle (m+1) (Real.log_pos (by norm_num : (1:ℝ)<2)))
  refine ⟨max S 100,le_max_right ..,?_⟩
  filter_upwards [eventually_ge_atTop (256:ℕ)] with n hn s h sz
  exact moving_phase_of_small_three hm hn ((le_max_right ..).trans h) sz (hs s ((le_max_left ..).trans h))

/-- A single degree threshold controls the entire square-root band for each
fixed cutoff. No coordinate threshold remains in the statement. -/
theorem fixed_cutoff_full_middle_errors_three {m : ℕ} (hm : 1≤m) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 (3*Real.sqrt n),
      HalfAngularErrors n m s := by
  obtain ⟨S,hs,large⟩ := moving_phase_comparison_three hm
  filter_upwards [large,middle_comparison_compact hm (show 0≤S by linarith)] with n hn hc s h
  rcases le_total s S with near|far
  · obtain ⟨v,w⟩ := hc s ⟨h.1,near⟩
    exact ⟨v.le,w.le⟩
  · exact hn s far h.2

/-- The assembly predicate on every moving coordinate in the band. -/
theorem fixed_cutoff_full_middle_three {m : ℕ} (hm : 1≤m) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 (3*Real.sqrt n),
      PhaseBoundsAt n (m+1) s (principalPhase n m s) := by
  filter_upwards [fixed_cutoff_full_middle_errors_three hm] with n h s hs
  exact scaled_phase_of_angular (h s hs).1 (h s hs).2


theorem moving_phase_of_small {m n : ℕ} (hm : 1≤m) (hn : 256≤n) {s : ℝ}
    (hs : 100≤s) (sz : s≤14/5*Real.sqrt n)
    (ph : ∀ z : ℂ, ‖z‖ ≤ movingRadius s →
      ‖((truncatedCycles (m+1) s).map Complex.ofRealHom).eval z‖ ≤ Real.log 2) :
    HalfAngularErrors n m s :=
  moving_phase_of_small_three hm hn hs (by linarith [Real.sqrt_nonneg n]) ph

theorem moving_phase_comparison {m : ℕ} (hm : 1≤m) :
    ∃ S : ℝ, 100 ≤ S ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, S≤s → s≤14/5*Real.sqrt n →
      HalfAngularErrors n m s := by
  obtain ⟨S,hS,late⟩ := moving_phase_comparison_three hm
  refine ⟨S,hS,?_⟩
  filter_upwards [late] with n h s lo hi
  exact h s lo (by linarith [Real.sqrt_nonneg n])

theorem fixed_cutoff_full_middle_errors {m : ℕ} (hm : 1≤m) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 (14/5*Real.sqrt n), HalfAngularErrors n m s := by
  filter_upwards [fixed_cutoff_full_middle_errors_three hm] with n h s hs
  exact h s ⟨hs.1,by linarith only [hs.2,Real.sqrt_nonneg n]⟩

theorem fixed_cutoff_full_middle {m : ℕ} (hm : 1≤m) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 (14/5*Real.sqrt n),
      PhaseBoundsAt n (m+1) s (principalPhase n m s) := by
  filter_upwards [fixed_cutoff_full_middle_errors hm] with n h s hs
  exact scaled_phase_of_angular (h s hs).1 (h s hs).2

end LongCycle
