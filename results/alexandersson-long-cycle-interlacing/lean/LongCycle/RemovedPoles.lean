import LongCycle.PrincipalResidues
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
namespace LongCycle
open Complex Filter
open scoped Topology BigOperators

/-- Removing a simple pole by taking divided differences keeps both functions entire. -/
structure EntireRatio where
  num : ℂ → ℂ
  den : ℂ → ℂ
  hnum : Differentiable ℂ num
  hden : Differentiable ℂ den

namespace EntireRatio

def value (f : EntireRatio) (z : ℂ) : ℂ := f.num z/f.den z

def residue (f : EntireRatio) (r : ℂ) : ℂ := f.num r/deriv f.den r

theorem entire_dslope (f : ℂ → ℂ) (hf : Differentiable ℂ f) (r : ℂ) :
    Differentiable ℂ (dslope f r) := by
  rw [←differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (Filter.univ_mem (f:=𝓝 r))).mpr hf.differentiableOn

def remove (f : EntireRatio) (r : ℂ) : EntireRatio where
  den := dslope f.den r
  num := dslope (fun z => f.num z-f.residue r * dslope f.den r z) r
  hden := entire_dslope _ f.hden r
  hnum := entire_dslope _ (f.hnum.sub ((entire_dslope _ f.hden r).const_mul _)) r

theorem den_remove (f : EntireRatio) {r z : ℂ} (hr : f.den r=0) (hz : z≠r) :
    (f.remove r).den z = f.den z/(z-r) := by
  simp [remove,dslope_of_ne _ hz,slope_def_field,hr]

theorem remove_value (f : EntireRatio) {r z : ℂ} (hr : f.den r=0)
    (simple : deriv f.den r≠0) (hz : z≠r) (hd : f.den z≠0) :
    (f.remove r).value z = f.value z - f.residue r/(z-r) := by
  have vanish : f.num r-f.residue r*dslope f.den r r=0 := by simp [residue,dslope_same,field,simple]
  rw [value,den_remove f hr hz]
  change dslope (fun w => f.num w-f.residue r*dslope f.den r w) r z / _ = _
  rw [dslope_of_ne _ hz,slope_def_field]
  rw [vanish,sub_zero,dslope_of_ne _ hz,slope_def_field,hr,sub_zero]
  unfold value
  field_simp [hd,sub_ne_zero.mpr hz]

theorem den_remove_at (f : EntireRatio) (r : ℂ) : (f.remove r).den r = deriv f.den r :=
  dslope_same _ _

theorem der_remove_at_other (f : EntireRatio) {r q : ℂ} (hr : f.den r=0)
    (hq : f.den q=0) (hne : q≠r) :
    deriv (f.remove r).den q = deriv f.den q/(q-r) := by
  have hx : (f.remove r).den =ᶠ[𝓝 q] fun z => f.den z/(z-r) :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hne) fun z hz => f.den_remove hr hz
  rw [hx.deriv_eq]
  have hh := ((f.hden q).hasDerivAt.div ((hasDerivAt_id q).sub_const r) (sub_ne_zero.mpr hne)).deriv
  change deriv (fun z => f.den z/(z-r)) q = _ at hh
  rw [hh]
  simp [hq,field]

theorem residue_remove_at_other (f : EntireRatio) {r q : ℂ} (hr : f.den r=0)
    (sr : deriv f.den r≠0) (hq : f.den q=0) (sq : deriv f.den q≠0) (hne : q≠r) :
    (f.remove r).residue q = f.residue q := by
  have vanish : f.num r-f.residue r*dslope f.den r r=0 := by simp [residue,dslope_same,field,sr]
  unfold residue
  rw [der_remove_at_other f hr hq hne]
  change dslope (fun z => f.num z - f.residue r * dslope f.den r z) r q / _ = _
  rw [dslope_of_ne _ hne,slope_def_field]
  rw [vanish,dslope_of_ne _ hne,slope_def_field,hq,hr]
  simp [field]
  exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)

end EntireRatio

def generatorRatio (k : ℕ) (s : ℝ) : EntireRatio where
  num z := (1+(Real.exp (-s):ℂ))*Complex.exp (-(((truncatedCycles k s).map Complex.ofRealHom).eval z))
  den z := 1+Complex.exp (z-s)
  hnum := by
    have hp := ((truncatedCycles k s).map Complex.ofRealHom).differentiable
    exact (Complex.differentiable_exp.comp hp.neg).const_mul _
  hden := by fun_prop

theorem generatorRatio_zero (k : ℕ) (s : ℝ) (d : ℤ) : (generatorRatio k s).den (pole s d)=0 :=
  (denominator_zero_iff _ _).mpr ⟨d,rfl⟩

theorem generatorRatio_deriv (k : ℕ) (s : ℝ) (d : ℤ) :
    deriv (generatorRatio k s).den (pole s d) = -1 := by
  have zero := generatorRatio_zero k s d
  change 1+Complex.exp (pole s d-s)=0 at zero
  change deriv (fun z : ℂ => 1+Complex.exp (z-s)) (pole s d) = -1
  have hh := ((hasDerivAt_const (pole s d) (1:ℂ)).add
    ((Complex.hasDerivAt_exp _).comp _ ((hasDerivAt_id _).sub_const (s:ℂ)))).deriv
  change deriv (fun z : ℂ => 1+Complex.exp (z-s)) (pole s d) = _ at hh
  rw [hh]
  simp only [mul_one,zero_add,id_eq]
  linear_combination zero

theorem generatorRatio_residue (k : ℕ) (s : ℝ) (d : ℤ) :
    (generatorRatio k s).residue (pole s d) = -pole s d*poleAmplitude k s d := by
  rw [EntireRatio.residue,generatorRatio_deriv]
  change _/(-1)= -pole s d*(_/pole s d)
  field_simp [pole_ne_zero]
  rfl

theorem pole_injective (s : ℝ) : Function.Injective (pole s) := by
  intro a b h
  have eq := congrArg Complex.im h
  simp [pole] at eq
  exact eq

/-- Both nearest poles removed, as a quotient of two entire functions. -/
def middleRemainder (k : ℕ) (s : ℝ) : EntireRatio :=
  ((generatorRatio k s).remove (pole s 0)).remove (pole s 1)


theorem nonprincipal_distance (s : ℝ) {d : ℤ} (d0 : d≠0) (d1 : d≠1) :
    ‖pole s (-1)‖≤‖pole s d‖ := by
  have hi : (3:ℤ)≤|1-2*d| := by
    rcases le_or_gt d 0 with le | gt
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have hi' : (3:ℝ)≤|1-2*(d:ℝ)| := by exact_mod_cast hi
  have sq := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr hi'
  rw [sq_abs] at sq
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [Complex.sq_norm,Complex.normSq_apply,pole]
  nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg Real.pi)]

theorem principal_distance_lt (s : ℝ) : ‖pole s 0‖<‖pole s (-1)‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [radius_sq,Complex.sq_norm,Complex.normSq_apply]
  simp [pole]
  nlinarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos]

theorem middleRemainder_regular (k : ℕ) (s : ℝ) :
    DifferentiableOn ℂ (middleRemainder k s).value (Metric.ball 0 ‖pole s (-1)‖) := by
  let f := generatorRatio k s
  let r := pole s 0
  let q := pole s 1
  let g := f.remove r
  have sep : q≠r := fun h => (by decide : (1:ℤ)≠0) (pole_injective s h)
  have dr := generatorRatio_deriv k s 0
  have dq := generatorRatio_deriv k s 1
  have zr : f.den r=0 := generatorRatio_zero k s 0
  have zq : f.den q=0 := generatorRatio_zero k s 1
  have gq : g.den q=0 := by rw [EntireRatio.den_remove _ zr sep,zq,zero_div]
  intro z hz
  have nonzero : (g.remove q).den z ≠ 0 := by
    by_cases eq : z=q
    · subst z
      rw [EntireRatio.den_remove_at,EntireRatio.der_remove_at_other f zr zq sep,dq]
      exact div_ne_zero (by norm_num) (sub_ne_zero.mpr sep)
    rw [EntireRatio.den_remove g gq eq]
    apply div_ne_zero _ (sub_ne_zero.mpr eq)
    by_cases ez : z=r
    · subst z; rw [EntireRatio.den_remove_at,dr]; norm_num
    rw [EntireRatio.den_remove _ zr ez]
    apply div_ne_zero _ (sub_ne_zero.mpr ez)
    intro bad
    obtain ⟨d,ed⟩ := (denominator_zero_iff s z).mp bad
    have h0 : d≠0 := fun e => ez (by simpa [e,r] using ed)
    have h1 : d≠1 := fun e => eq (by simpa [e,q] using ed)
    exact (nonprincipal_distance s h0 h1).not_gt (by simpa [ed] using hz)
  exact (((g.remove q).hnum z).div ((g.remove q).hden z) nonzero).differentiableWithinAt

def geometricPart (p H z : ℂ) : ℂ := H*p/(p-z)

theorem middleRemainder_value (k : ℕ) (s : ℝ) {z : ℂ} (hz : ‖z‖<‖pole s 0‖) :
    (middleRemainder k s).value z = poleGenerator k s z -
      geometricPart (pole s 0) (poleAmplitude k s 0) z -
      geometricPart (pole s 1) (poleAmplitude k s 1) z := by
  let f := generatorRatio k s
  let r := pole s 0
  let q := pole s 1
  let g := f.remove r
  have sep : q≠r := fun h => (by decide : (1:ℤ)≠0) (pole_injective s h)
  have dr : deriv f.den r≠0 := (generatorRatio_deriv k s 0) ▸ (by norm_num)
  have dq : deriv f.den q≠0 := (generatorRatio_deriv k s 1) ▸ (by norm_num)
  have zr : f.den r=0 := generatorRatio_zero k s 0
  have zq : f.den q=0 := generatorRatio_zero k s 1
  have gq : g.den q=0 := by rw [EntireRatio.den_remove _ zr sep,zq,zero_div]
  have sgq : deriv g.den q≠0 := by rw [EntireRatio.der_remove_at_other f zr zq sep]; exact div_ne_zero dq (sub_ne_zero.mpr sep)
  have dz : f.den z≠0 := by
    intro bad
    obtain ⟨d,ed⟩ := (denominator_zero_iff s z).mp bad
    exact hz.not_ge (ed ▸ nearest_pole s d)
  have nr : z≠r := fun he => dz (he ▸ zr)
  have nq : z≠q := fun he => dz (he ▸ zq)
  have dg : g.den z≠0 := by rw [EntireRatio.den_remove f zr nr]; exact div_ne_zero dz (sub_ne_zero.mpr nr)
  change (g.remove q).value z=_
  rw [EntireRatio.remove_value g gq sgq nq dg,EntireRatio.remove_value f zr dr nr dz,
    EntireRatio.residue_remove_at_other f zr dr zq dq sep]
  rw [show f.residue r = _ from generatorRatio_residue k s 0,
    show f.residue q = _ from generatorRatio_residue k s 1]
  change poleGenerator k s z - -r*poleAmplitude k s 0/(z-r) - -q*poleAmplitude k s 1/(z-q) = _
  simp only [geometricPart,←neg_sub r z,←neg_sub q z,div_neg,neg_mul,neg_div,neg_neg]
  ring

end LongCycle
