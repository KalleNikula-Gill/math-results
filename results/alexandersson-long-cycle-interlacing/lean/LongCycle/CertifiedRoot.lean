import LongCycle.NumericSound
import LongCycle.RootSigns

noncomputable section
namespace LongCycle.Finite
open Polynomial

theorem eval_scaled (p : List ℤ) (a : ℕ) :
    evalFrom (p.reverse.map (· * scale)) a 0 =
      (scale : ℝ) * (ofCoeffs p).eval (-(a:ℝ)/denominator) := by
  induction p with
  | nil => simp [evalFrom,ofCoeffs]
  | cons c p ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    unfold evalFrom at ih ⊢
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    simp only [ofCoeffs,eval_add,eval_C,eval_mul,eval_X,Int.cast_mul]
    ring

/-- The two endpoint checks used by the large certificate entail a genuine
zero in the open interval, including when a boundary equals zero or one. -/
theorem checked_gap_root (p : List ℤ) (l u : ℕ) (hlu : l < u) (hu : u ≤ denominator)
    (hs : let sc := p.reverse.map (· * scale)
          checkedSign sc p.length l * checkedSign sc p.length u < 0) :
    ∃ z ∈ Set.Ioo (-(u:ℝ)/denominator) (-(l:ℝ)/denominator), (ofCoeffs p).IsRoot z := by
  let sc := p.reverse.map (· * scale)
  change checkedSign sc p.length l * checkedSign sc p.length u < 0 at hs
  have hlen : sc.length = p.length := by simp [sc]
  rw [←hlen] at hs
  have hl := checkedSign_spec sc l (hlu.le.trans hu)
  have hh := checkedSign_spec sc u hu
  have hd : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hscale : 0 < (scale:ℝ) := by norm_num [scale]
  have hsgn : evalFrom sc u 0 * evalFrom sc l 0 < 0 := by
    rcases mul_neg_iff.mp hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact mul_neg_of_neg_of_pos (hh.1.mp h₂) (hl.2.mp h₁)
    · exact mul_neg_of_pos_of_neg (hh.2.mp h₂) (hl.1.mp h₁)
  change evalFrom (p.reverse.map (· * scale)) u 0 *
    evalFrom (p.reverse.map (· * scale)) l 0 < 0 at hsgn
  rw [eval_scaled,eval_scaled] at hsgn
  apply root_in_open_gap (div_lt_div_of_pos_right (neg_lt_neg (Nat.cast_lt.mpr hlu)) hd)
  by_contra! hn
  have hh' := mul_nonneg (mul_self_nonneg (scale:ℝ)) hn
  linarith only [hsgn,hh']

end LongCycle.Finite
