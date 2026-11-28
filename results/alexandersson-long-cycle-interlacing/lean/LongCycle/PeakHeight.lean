import LongCycle.SymmetricMassGrid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace LongCycle.Series

/-- The sequence (1+1/n)^n is increasing, by differentiating its logarithm. -/
private theorem self_power_mono {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    (((a:ℝ)+1)/a)^a ≤ (((b:ℝ)+1)/b)^b := by
  let f (x : ℝ) := x*(Real.log (x+1)-Real.log x)
  have hd {x : ℝ} (hx : 0<x) : HasDerivAt f
      (Real.log ((x+1)/x)-1/(x+1)) x := by
    have xp : x+1≠0 := by positivity
    have H := (hasDerivAt_id x).mul (((Real.hasDerivAt_log xp).comp x ((hasDerivAt_id x).add_const 1)).sub (Real.hasDerivAt_log hx.ne'))
    convert H using 1
    rw [Real.log_div xp hx.ne']
    simp only [Pi.sub_apply,Function.comp_apply,id_eq,one_div,one_mul]
    field_simp; ring
  have dif : DifferentiableOn ℝ f (Set.Ioi 0) :=
    fun _ hx => (hd hx).differentiableAt.differentiableWithinAt
  have mono : MonotoneOn f (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) dif.continuousOn (dif.mono interior_subset)
    intro x hx
    have pos : 0<x := interior_subset hx
    rw [(hd pos).deriv]
    have lo := Real.one_sub_inv_le_log_of_pos (div_pos (show 0<x+1 by positivity) pos)
    have eq : 1-((x+1)/x)⁻¹=1/(x+1) := by
      field_simp; ring
    linarith only [eq,lo]
  have ap : (0:ℝ)<a := by exact_mod_cast ha
  have bp : (0:ℝ)<b := by exact_mod_cast (ha.trans_le hab)
  have H := Real.exp_le_exp.mpr (mono ap bp (by exact_mod_cast hab))
  dsimp [f] at H
  rwa [←Real.log_div (by positivity) ap.ne',←Real.log_div (by positivity) bp.ne',
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (div_pos (by positivity) ap),
    Real.exp_log (div_pos (by positivity) bp)] at H

private theorem binMass_at_mode {n j : ℕ} (hn : 0<n) (hj : j≤n) :
    binMass n j ((j:ℝ)/n) = (n.choose j:ℝ)*(j:ℝ)^j*((n-j:ℕ):ℝ)^(n-j)/(n:ℝ)^n := by
  have np : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have comp : 1-(j:ℝ)/n=((n-j:ℕ):ℝ)/n := by rw [Nat.cast_sub hj]; field_simp
  rw [binMass,comp,div_pow,div_pow]
  have den : (n:ℝ)^n=(n:ℝ)^j*(n:ℝ)^(n-j) := by rw [←pow_add,Nat.add_sub_of_le hj]
  rw [den]; field_simp

/-- At fixed positive success count j, the maximal binomial atom decreases
as trials are added. The formula is exact for every n>j. -/
theorem binMass_mode_step {n j : ℕ} (hj : j<n) :
    binMass (n+1) j ((j:ℝ)/(n+1)) ≤ binMass n j ((j:ℝ)/n) := by
  let t := n-j
  have tp : 0<t := by dsimp [t]; omega
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have ec : n+1-j = t+1 := by dsimp [t]; omega
  have cc : ((n+1).choose j:ℝ)*((t:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)+1) := by
    exact_mod_cast (show (n+1).choose j*(t+1) = n.choose j*(n+1) by
      rw [←ec,Nat.choose_mul_succ_eq n j])
  have eq : binMass (n+1) j ((j:ℝ)/(n+1)) * (((n:ℝ)+1)/n)^n =
      binMass n j ((j:ℝ)/n) * (((t:ℝ)+1)/t)^t := by
    rw [←Nat.cast_add_one n,binMass_at_mode (by omega : 0<n+1) (by omega : j≤n+1),
      binMass_at_mode (by omega : 0<n) hj.le,ec]
    change _ = (n.choose j:ℝ)*(j:ℝ)^j*(t:ℝ)^t/(n:ℝ)^n*(((t:ℝ)+1)/t)^t
    push_cast
    rw [pow_succ ((n:ℝ)+1),pow_succ ((t:ℝ)+1),div_pow,div_pow]
    have prod : ((n+1).choose j:ℝ)*(j:ℝ)^j*(((t:ℝ)+1)^t*((t:ℝ)+1)) =
        ((n.choose j:ℝ)*((n:ℝ)+1))*(j:ℝ)^j*((t:ℝ)+1)^t := by
      rw [←cc]; ring
    rw [prod]
    field_simp
  have m := self_power_mono tp (show t≤n by dsimp [t]; omega)
  have mass := binMass_nonneg (n:=n) (j:=j) (x:=(j:ℝ)/n)
    ⟨div_nonneg (Nat.cast_nonneg _) np.le,(div_le_one np).mpr (by exact_mod_cast hj.le)⟩
  apply le_of_mul_le_mul_right _ (show 0<(((n:ℝ)+1)/n)^n by positivity)
  rw [eq]
  exact mul_le_mul_of_nonneg_left m mass

/-- In rows at least twice the success index, the symmetric binomial height
controls the maximum for all parameters. -/
theorem binMass_mode_le_central {n j : ℕ} (hj : 0<j) (hn : 2*j≤n) :
    binMass n j ((j:ℝ)/n) ≤ 1/Real.sqrt (3*(j:ℝ)+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have unit : (j:ℝ)/(2*j:ℕ) ∈ Set.Icc 0 1 := by
      have jp : (0:ℝ)<j := by exact_mod_cast hj
      push_cast
      exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
    exact (symmetric_mass_le unit j).trans (centralHeight_le _)
  | succ n hn ih =>
    rw [Nat.cast_add_one]
    exact (binMass_mode_step (by omega : j<n)).trans ih

end LongCycle.Series
