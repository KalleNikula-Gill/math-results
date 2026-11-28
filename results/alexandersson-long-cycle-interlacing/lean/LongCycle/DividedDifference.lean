import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace LongCycle
open Polynomial Finset

/-- The coefficient just above the degree of the nodal interpolant vanishes.
This is the cancellation at m-D=-1 in the consecutive residue comparison. -/
theorem divided_difference_cancellation {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (w : ι → K) (hs : 2 ≤ s.card) (hinj : Set.InjOn w s)
    (hn : ∀ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, (w i)⁻¹ * ∏ j ∈ s.erase i, (1-w j/w i)⁻¹ = 0 := by
  let f : K[X] := X^(s.card-2)
  have hd : f.degree < s.card := by
    simp only [f,degree_X_pow]
    exact_mod_cast (show s.card-2 < s.card by omega)
  have he := Lagrange.eq_interpolate_of_eval_eq (fun i => w i^(s.card-2)) hinj hd (by simp [f])
  have hc := congrArg (fun p : K[X] => p.coeff (s.card-1)) he
  have hf : f.coeff (s.card-1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by simp only [f,natDegree_X_pow]; omega)
  have hb (i : ι) (hi : i ∈ s) :
      (Lagrange.basis s w i).coeff (s.card-1) = Lagrange.nodalWeight s w i := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,←Lagrange.nodal_erase_eq_nodal_div hi,
      coeff_C_mul,← Finset.card_erase_of_mem hi,← Lagrange.natDegree_nodal (s:=s.erase i) (v:=w)]
    rw [←leadingCoeff, Lagrange.nodal_monic, mul_one]
  change f.coeff (s.card-1) = (Lagrange.interpolate s w (fun i => w i^(s.card-2))).coeff _ at hc
  rw [hf,Lagrange.interpolate_apply,finset_sum_coeff] at hc
  refine (Finset.sum_congr rfl fun i hi => ?_).trans hc.symm
  rw [coeff_C_mul,hb i hi,Lagrange.nodalWeight]
  have hfac (j : ι) : (1-w j/w i)⁻¹ = w i*(w i-w j)⁻¹ := by
    rw [show 1-w j/w i = (w i-w j)/w i by field_simp [hn i hi], inv_div, div_eq_mul_inv]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem hi,←mul_assoc]
  congr 1
  rw [show s.card-1 = (s.card-2)+1 by omega,pow_succ]
  field_simp [hn i hi]

end LongCycle
