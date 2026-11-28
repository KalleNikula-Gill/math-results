import LongCycle.TransitionUniform
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace LongCycle.Tilt
open scoped BigOperators
open Real

def scale (s : ℝ) (k : ℕ) : ℝ := ‖pole s 0‖/(Real.pi*Real.sqrt ((k:ℝ)-1))
def profile (A x : ℝ) := 1/(1+(x/A)^2)^2
def primitive (A x : ℝ) := A/2*(Real.arctan (x/A)+(x/A)/(1+(x/A)^2))
def moment (A x : ℝ) := A^2/2*(1-1/(1+(x/A)^2))

private theorem primitive_deriv {A : ℝ} (hp : 0<A) (x : ℝ) :
    HasDerivAt (primitive A) (profile A x) x := by
  have t := (hasDerivAt_id x).div_const A
  have den := (hasDerivAt_const x (1:ℝ)).add (t.pow 2)
  have h := (t.arctan.add (t.div den (by dsimp; positivity))).const_mul (A/2)
  convert h using 1
  simp only [profile,Pi.add_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_add]
  field_simp
  ring

private theorem moment_deriv {A : ℝ} (hp : 0<A) (x : ℝ) :
    HasDerivAt (moment A) (x*profile A x) x := by
  have t := (hasDerivAt_id x).div_const A
  have den := (hasDerivAt_const x (1:ℝ)).add (t.pow 2)
  have h := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_const x (1:ℝ)).div den (by dsimp; positivity))).const_mul (A^2/2)
  convert h using 1
  simp only [profile,Pi.add_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_add]
  field_simp
  ring

private theorem arctan_lower {y : ℝ} (hy : 0≤y) : y/(1+y^2) ≤ Real.arctan y := by
  have h := (convex_Icc (0:ℝ) y).mul_sub_le_image_sub_of_le_deriv
    Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
    (C:=1/(1+y^2)) (fun z hz => by
      rw [Real.deriv_arctan]
      have hh := interior_subset hz
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add_left (pow_le_pow_left₀ hh.1 hh.2 _) _)
    0 ⟨le_rfl,hy⟩ y ⟨hy,le_rfl⟩ hy
  simpa [div_eq_mul_inv,mul_comm] using h

private theorem primitive_bound {A x : ℝ} (hp : 0<A) (hx : 0≤x) : primitive A x ≤ A*Real.pi/4 := by
  let z := x/A
  have hz : 0≤z := div_nonneg hx hp.le
  have h : Real.arctan z+z/(1+z^2)≤Real.pi/2 := by
    rcases hz.eq_or_lt with zero | pos
    · rw [←zero]; simp; positivity
    have h := arctan_lower (inv_nonneg.mpr pos.le)
    rw [Real.arctan_inv_of_pos pos] at h
    have eq : z⁻¹/(1+(z⁻¹)^2) = z/(1+z^2) := by field_simp; ring
    linarith only [h,eq]
  change A/2*(Real.arctan z+z/(1+z^2))≤_
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0≤A/2)]

private theorem moment_bound {A : ℝ} (x : ℝ) : moment A x ≤ A^2/2 := by
  unfold moment
  have t : 0≤(A^2/2)*(1/(1+(x/A)^2)) := by positivity
  linarith

private theorem profile_antitone {A x y : ℝ} (ha : 0<A) (hx : 0≤x) (hxy : x≤y) :
    profile A y ≤ profile A x := by
  unfold profile
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left
    (pow_le_pow_left₀ (div_nonneg hx ha.le) (div_le_div_of_nonneg_right hxy ha.le) 2) 1) 2

/-- A rectangular grid estimate for the value and first moment of the
rational majorant. The primitive uses the integral of (1+x²)⁻². -/
theorem profile_grid {A a b : ℝ} (hA : 0<A) (ha : 0≤a) (hb : 0≤b) (N : ℕ) :
    (∑ j ∈ Finset.range N, (a*((j:ℝ)+1)+b)*profile A ((j:ℝ)+1)) ≤
    (a+b)*(A*Real.pi/4)+a*(A^2/2) := by
  let P := fun x => (a+b)*primitive A x+a*moment A x
  have der (x : ℝ) : HasDerivAt P ((a*x+a+b)*profile A x) x := by
    convert ((primitive_deriv hA x).const_mul (a+b)).add ((moment_deriv hA x).const_mul a) using 1
    ring
  have cont : Continuous P := continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt)
  have diff : Differentiable ℝ P := (fun x => (der x).differentiableAt)
  have inc (j : ℕ) : (a*((j:ℝ)+1)+b)*profile A ((j:ℝ)+1) ≤ P (j+1)-P j := by
    have jy : (j:ℝ) ≤ (j:ℝ)+1 := by linarith
    have h := (convex_Icc (j:ℝ) (j+1)).mul_sub_le_image_sub_of_le_deriv
      cont.continuousOn diff.differentiableOn (C:=(a*((j:ℝ)+1)+b)*profile A ((j:ℝ)+1))
      (fun z hz => by
        have hz' := interior_subset hz
        rw [(der z).deriv]
        apply mul_le_mul _ (profile_antitone hA ((Nat.cast_nonneg _).trans hz'.1) hz'.2)
          (by dsimp [profile]; positivity) (by nlinarith only [mul_nonneg ha ((Nat.cast_nonneg _).trans hz'.1),ha,hb])
        nlinarith only [mul_le_mul_of_nonneg_left hz'.1 ha])
      (j:ℝ) ⟨le_rfl,jy⟩ (j+1) ⟨jy,le_rfl⟩ jy
    simpa only [add_sub_cancel_left,mul_one] using h
  have hsum := Finset.sum_le_sum (fun j (_ : j∈Finset.range N) => inc j)
  have tel := Finset.sum_range_sub (fun j : ℕ => P j) N
  push_cast at tel
  have h0 : P 0=0 := by simp [P,primitive,moment]
  rw [tel,h0,sub_zero] at hsum
  apply hsum.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (primitive_bound hA (Nat.cast_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left (moment_bound _) ha)

theorem scale_pos {k : ℕ} (hk : 2≤k) (s : ℝ) : 0<scale s k := by
  have hi : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
  exact div_pos (norm_pos_iff.mpr (pole_ne_zero _ _)) (mul_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith)))

/-- Rational majorant at an arbitrary moving coordinate and cycle threshold. -/
theorem pole_profile {k : ℕ} (hk : 5≤k) (s : ℝ) (i : ℕ) :
    ‖poleMultiplier s ((i:ℤ)+1)‖^(k-1) ≤ profile (scale s k) i := by
  let R := ‖pole s 0‖
  let p := ‖pole s ((i:ℤ)+1)‖
  let x := 4*Real.pi^2*(i:ℝ)*(i+1)/R^2
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero _ _)
  have pp : 0<p := norm_pos_iff.mpr (pole_ne_zero _ _)
  have xp : 0≤x := by dsimp [x]; positivity
  have hkr : 5≤(k:ℝ) := by exact_mod_cast hk
  have diff : (p/R)^2=1+x := by
    have q := pole_norm_sq s ((i:ℤ)+1)
    have r := radius_sq s
    push_cast at q
    change p^2=_ at q
    change R^2=_ at r
    rw [div_pow]
    dsimp only [x]; field_simp; nlinarith only [q,r]
  have mag : ((i:ℝ)/(scale s k))^2 ≤ (((k:ℝ)-1)/4)*x := by
    have sq := Real.sq_sqrt (show 0≤(k:ℝ)-1 by linarith)
    dsimp only [x,scale]
    change ((i:ℝ)/(R/(Real.pi*Real.sqrt ((k:ℝ)-1))))^2≤_
    rw [div_div_eq_mul_div,div_pow,mul_pow,mul_pow,sq]
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right (sq_pos_of_pos rp)]
    nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (sq_nonneg Real.pi)) (show 0≤(k:ℝ)-1 by linarith)]
  have be := one_add_mul_self_le_rpow_one_add (by linarith only [xp] : -1≤x) (show 1≤((k:ℝ)-1)/4 by linarith)
  have pw : (1+((i:ℝ)/scale s k)^2)^2 ≤ (p/R)^(k-1) := by
    calc
      _ ≤ ((1+x)^(((k:ℝ)-1)/4))^(2:ℕ) := pow_le_pow_left₀ (by positivity) ((add_le_add_left mag 1).trans be) 2
      _ = _ := by
        rw [←diff,←Real.rpow_mul_natCast (by positivity),←Real.rpow_natCast_mul (by positivity)]
        norm_num only [Nat.cast_ofNat]
        rw [show (2:ℝ)*(((k:ℝ)-1)/4*2)=((k-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1≤k)]; push_cast; ring,
          Real.rpow_natCast]
  have inv := one_div_le_one_div_of_le (show 0<(1+((i:ℝ)/scale s k)^2)^2 by positivity) pw
  simpa [profile,poleMultiplier,R,p,one_div,←inv_pow] using inv


private theorem positive_grid {k : ℕ} (hk : 5≤k) (s : ℝ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (N : ℕ) :
    (∑ j ∈ Finset.range N, (a*(j:ℝ)+b)*‖poleMultiplier s ((j:ℤ)+1)‖^(k-1)) ≤
    b+(a+b)*(scale s k*Real.pi/4)+a*((scale s k)^2/2) := by
  have hA := scale_pos (by omega : 2≤k) s
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    have h0 : ‖poleMultiplier s ((0:ℤ)+1)‖^(k-1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (transition_unit_norm _ _)
    have hsum := Finset.sum_le_sum (fun (j : ℕ) (_ : j∈Finset.range N) =>
      mul_le_mul_of_nonneg_left (pole_profile hk s (j+1)) (by positivity : 0≤a*((j+1:ℕ):ℝ)+b))
    push_cast at hsum ⊢
    have hinc := hsum.trans (profile_grid hA ha hb N)
    have hb' := mul_le_mul_of_nonneg_left h0 hb
    simp only [mul_zero,zero_add] at *
    linarith only [hb',hinc]

private theorem paired_finite {f : ℤ→ℝ} (nf : ∀ d,0≤f d) (sy : ∀ j : ℕ, f (-(j:ℤ))=f ((j:ℤ)+1))
    {B : ℝ} (h : ∀ N, (∑ j ∈ Finset.range N, f ((j:ℤ)+1))≤B) (T : Finset ℤ) :
    (∑ i ∈ T, f i) ≤ 2*B := by
  let a (i : ℕ) := f ((i:ℤ)+1)
  have sm : Summable a := summable_of_sum_range_le (fun i => nf _) h
  have bound : (∑' j, a j) ≤ B := Real.tsum_le_of_sum_range_le (fun i => nf _) h
  have sb := (summable_nat_add_iff 1).2 sm
  have righta : HasSum (fun i : ℕ => f (-((i:ℤ)+1))) (∑' i, a (i+1)) := by
    apply sb.hasSum.congr_fun
    intro i; simpa [a] using sy (i+1)
  have lefta : HasSum (fun i : ℕ => f ((i:ℤ)+1)) (∑' i,a i) := sm.hasSum
  have whole := lefta.of_add_one_of_neg_add_one righta
  apply (whole.summable.sum_le_tsum T (fun i _ => nf i)).trans
  rw [whole.tsum_eq]
  have h0 : f 0=a 0 := by simpa [a] using sy 0
  rw [h0]
  linarith only [sm.tsum_eq_zero_add,bound]

theorem lattice_weighted {k : ℕ} (hk : 5≤k) (s : ℝ) (T : Finset ℤ) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) :
    (∑ i ∈ T, (a*|1-2*(i:ℝ)|+b)*‖poleMultiplier s i‖^(k-1)) ≤
    2*((a+b)+(3*a+b)*(scale s k*Real.pi/4)+2*a*((scale s k)^2/2)) := by
  let f (i : ℤ) := (a*|1-2*(i:ℝ)|+b)*‖poleMultiplier s i‖^(k-1)
  have pos (i : ℤ) : 0≤f i := by dsimp [f]; positivity
  have freq (j : ℕ) : |1-2*(((j:ℤ)+1:ℤ):ℝ)|=2*(j:ℝ)+1 := by
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) j])]
    ring
  have sym (j : ℕ) : f (-(j:ℤ))=f ((j:ℤ)+1) := by
    simp only [f,transition_norm_symm,freq,Int.cast_neg,Int.cast_natCast]
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])]
    ring
  apply paired_finite pos sym
  intro N
  have h := positive_grid hk s (mul_nonneg (by norm_num : (0:ℝ)≤2) ha) (add_nonneg ha hb) N
  dsimp only [f]
  simp_rw [freq]
  have cong (j:ℕ) : a*(2*(j:ℝ)+1)+b=2*a*j+(a+b) := by ring
  simp only [cong]
  linarith

theorem lattice_zero {k : ℕ} (hk : 5≤k) (s : ℝ) (T : Finset ℤ) :
    (∑ i ∈ T, ‖poleMultiplier s i‖^(k-1)) ≤ 2+Real.pi*scale s k/2 := by
  have h := lattice_weighted hk s T (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
  simp only [zero_mul,zero_add,one_mul,mul_zero,add_zero] at h
  linarith

theorem lattice_first {k : ℕ} (hk : 5≤k) (s : ℝ) (T : Finset ℤ) :
    (∑ i ∈ T, |1-2*(i:ℝ)| * ‖poleMultiplier s i‖^(k-1)) ≤
      2+3*Real.pi*scale s k/2+2*(scale s k)^2 := by
  have h := lattice_weighted hk s T (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤0)
  simp only [one_mul,add_zero,mul_one] at h
  linarith


theorem scale_large_ratio {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) : scale s k ≤ (101/100)*Real.sqrt ((n:ℝ)/k) := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have k11 : 11≤(k:ℝ) := by exact_mod_cast hk
  have n704 : 704≤(n:ℝ) := by exact_mod_cast (show 704≤n by omega)
  have npos : (0:ℝ)≤n := Nat.cast_nonneg _
  have hpi : (197/20:ℝ) ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_d2,sq_nonneg (Real.pi-3.14)]
  have hpu := (sq_le_sq₀ Real.pi_pos.le (by norm_num : (0:ℝ)≤4)).2 Real.pi_lt_four.le
  have hr : ‖pole s 0‖^2 ≤ (91/10)*(n:ℝ) := by
    have sq := (sq_le_sq₀ hs (by positivity)).2 ht
    rw [mul_pow,Real.sq_sqrt npos] at sq
    rw [radius_sq]
    nlinarith only [sq,hpu,n704]
  have pcl : (91/10)*(k:ℝ) ≤ (101/100:ℝ)^2*Real.pi^2*((k:ℝ)-1) := by
    nlinarith only [k11,mul_nonneg (sub_nonneg.mpr hpi) (show 0≤(k:ℝ)-1 by linarith)]
  apply (sq_le_sq₀ (scale_pos (by omega) s).le (by positivity)).mp
  rw [scale,div_pow,mul_pow,mul_pow,Real.sq_sqrt (show 0≤(k:ℝ)-1 by linarith),
    Real.sq_sqrt (div_nonneg npos kp.le)]
  rw [←mul_div_assoc,div_le_div_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) (by linarith)) kp]
  nlinarith only [mul_le_mul_of_nonneg_right hr kp.le,mul_le_mul_of_nonneg_right pcl npos]

theorem lattice_first_large_ratio {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) (T : Finset ℤ) :
    (∑ i ∈ T, |1-2*(i:ℝ)| * ‖poleMultiplier s i‖^(k-1)) ≤ (27/10)*((n:ℝ)/k) := by
  let L := (n:ℝ)/k
  let A := scale s k
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have L64 : 64≤L := (le_div_iff₀ kp).2 (by exact_mod_cast hl)
  have nn : 0≤L := by linarith
  have ss := Real.sq_sqrt nn
  have sh : 8≤Real.sqrt L := (Real.le_sqrt (by norm_num) nn).2 (by norm_num; exact L64)
  have lo : 8*Real.sqrt L≤L := by nlinarith only [ss,mul_nonneg (sub_nonneg.mpr sh) (Real.sqrt_nonneg L)]
  have ab : A≤101/100*Real.sqrt L := scale_large_ratio hk hl hs ht
  have an := (scale_pos (by omega : 2≤k) s).le
  have aq := (sq_le_sq₀ an (by positivity)).2 ab
  rw [mul_pow,ss] at aq
  have pi3 : Real.pi≤315/100 := by linarith only [Real.pi_lt_d2]
  have pr := mul_le_mul pi3 ab an (by norm_num)
  refine (lattice_first (by omega) s T).trans ?_
  change 2+3*Real.pi*A/2+2*A^2≤27/10*L
  nlinarith only [L64,lo,aq,pr]

theorem interaction_radius {k : ℕ} (hk : 11≤k) {s : ℝ} (hs : 0≤s) (ht : s≤2*(k:ℝ)) :
    ‖pole s 0‖/(Real.pi*k) ≤ 129/200 := by
  have ki : 11≤(k:ℝ) := by exact_mod_cast hk
  have kp : (0:ℝ)<k := by linarith
  have hp : (197/20:ℝ) ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_d2,sq_nonneg (Real.pi-3.14)]
  have sq := (sq_le_sq₀ hs (by positivity)).2 ht
  have kk := (sq_le_sq₀ (by norm_num) kp.le).2 ki
  apply (div_le_iff₀ (mul_pos Real.pi_pos kp)).2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [radius_sq,mul_pow,mul_pow]
  have enough : (4:ℝ)*(k:ℝ)^2 + Real.pi^2 ≤ (129/200:ℝ)^2*(Real.pi^2*(k:ℝ)^2) := by
    nlinarith only [kk,hp,mul_nonneg (sub_nonneg.mpr hp)
      (show 0≤(129/200:ℝ)^2*(k:ℝ)^2-1 by nlinarith only [kk])]
  nlinarith only [sq,enough]

end LongCycle.Tilt

