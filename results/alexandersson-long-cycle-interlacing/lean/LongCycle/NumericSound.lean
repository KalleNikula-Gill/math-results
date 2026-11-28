import LongCycle.Finite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace LongCycle.Finite

/-- Exact Horner evaluation in the coordinate -a/D, with descending coefficients. -/
def evalFrom (p : List ℤ) (a : ℕ) (w : ℝ) : ℝ :=
  p.foldl (fun (v : ℝ) (c : ℤ) => (c : ℝ) - (a : ℝ)/(denominator : ℝ)*v) w

private theorem denom_pos : 0 < (denominator:ℝ) := by norm_num [denominator]

private theorem floor_bounds (x : ℤ) :
    ((x >>> 270 : ℤ) : ℝ) ≤ (x : ℝ) / denominator ∧
    (x : ℝ) / denominator ≤ ((x >>> 270 : ℤ) : ℝ) + 1 := by
  have hd : 0 < (denominator:ℤ) := by norm_num [denominator]
  rw [Int.shiftRight_eq_div_pow]
  change (((x / (denominator:ℤ)):ℤ):ℝ) ≤ (x:ℝ)/denominator ∧
    (x:ℝ)/denominator ≤ (((x / (denominator:ℤ)):ℤ):ℝ) + 1
  constructor
  · apply (le_div_iff₀ denom_pos).mpr
    exact_mod_cast Int.ediv_mul_le x hd.ne'
  · apply (div_le_iff₀ denom_pos).mpr
    exact_mod_cast (Int.lt_ediv_add_one_mul_self x hd).le

theorem approx_error_aux (p : List ℤ) (a : ℕ) (ha : a ≤ denominator) (w : ℤ) (z : ℝ) :
    |((p.foldl (fun r c => c - (((a : ℤ)*r) >>> 270)) w : ℤ) : ℝ) - evalFrom p a z| ≤
      |(w : ℝ)-z| + p.length := by
  let t : ℝ := (a:ℝ)/denominator
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg a) denom_pos.le
  have hu : t ≤ 1 := (div_le_one denom_pos).mpr (by exact_mod_cast ha)
  induction p generalizing w z with
  | nil => simp [evalFrom]
  | cons c p ih =>
    have hb := floor_bounds ((a:ℤ)*w)
    have hm : (((a:ℤ)*w:ℤ):ℝ)/denominator = t*(w:ℝ) := by push_cast; dsimp [t]; ring
    rw [hm] at hb
    let f : ℤ := ((a:ℤ)*w) >>> 270
    have herr : |t*(w:ℝ)-(f:ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by dsimp [f]; linarith [hb.1],by dsimp [f]; linarith [hb.2]⟩
    have hstep : |((c-f:ℤ):ℝ)-((c:ℝ)-t*z)| ≤ |(w:ℝ)-z|+1 := by
      calc
        _ = |(t*(w:ℝ)-(f:ℝ)) + t*(z-(w:ℝ))| := by push_cast; congr 1; ring
        _ ≤ |t*(w:ℝ)-(f:ℝ)| + |t*(z-(w:ℝ))| := abs_add_le _ _
        _ ≤ 1 + 1*|z-(w:ℝ)| := by
          rw [abs_mul,abs_of_nonneg ht]
          exact add_le_add herr (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
        _ = _ := by rw [one_mul,abs_sub_comm]; ring
    have hh := ih (c-f) ((c:ℝ)-t*z)
    change _ ≤ _ + ((p.length+1:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact hh.trans (by linarith [hstep])

theorem approx_error (p : List ℤ) (a : ℕ) (ha : a ≤ denominator) :
    |(approx p a : ℝ) - evalFrom p a 0| ≤ p.length := by
  simpa [approx] using approx_error_aux p a ha 0 0

private theorem exact_invariant (p : List ℤ) (a : ℕ) (w d : ℤ) (z : ℝ)
    (hd : (d:ℝ)*z = (denominator:ℝ)*(w:ℝ)) :
    (denominator:ℝ) * ((p.foldl (fun (wd : ℤ × ℤ) c =>
      (c*wd.2-(a:ℤ)*wd.1,wd.2*(denominator:ℤ))) (w,d)).1 : ℝ) =
    ((d:ℝ)*(denominator:ℝ)^p.length) * evalFrom p a z := by
  induction p generalizing w d z with
  | nil => simpa [evalFrom] using hd.symm
  | cons c p ih =>
    let D : ℝ := denominator
    let t : ℝ := (a:ℝ)/D
    have ht : D*t = (a:ℝ) := by dsimp [t,D]; field_simp [denom_pos.ne']
    have hn : ((d*(denominator:ℤ):ℤ):ℝ)*((c:ℝ)-t*z) = D*((c*d-(a:ℤ)*w:ℤ):ℝ) := by
      push_cast
      change (d:ℝ)*D*((c:ℝ)-t*z) = _
      calc
        _ = D*(c:ℝ)*(d:ℝ) - (D*t)*((d:ℝ)*z) := by ring
        _ = _ := by rw [ht,hd]; dsimp [D]; ring
    have hh := ih (c*d-(a:ℤ)*w) (d*(denominator:ℤ)) ((c:ℝ)-t*z) hn
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    change _ = _ * evalFrom p a ((c:ℝ)-t*z)
    rw [hh]
    push_cast
    ring

theorem exact_identity (p : List ℤ) (a : ℕ) :
    (denominator:ℝ)*(exact p a : ℝ) = (denominator:ℝ)^p.length * evalFrom p a 0 := by
  simpa [exact] using exact_invariant p a 0 1 0 (by simp)

theorem checkedSign_spec (p : List ℤ) (a : ℕ) (ha : a ≤ denominator) :
    (checkedSign p p.length a < 0 ↔ evalFrom p a 0 < 0) ∧
    (0 < checkedSign p p.length a ↔ 0 < evalFrom p a 0) := by
  have bound := abs_le.mp (approx_error p a ha)
  simp only [checkedSign]
  split_ifs with h h'
  · have hc : (p.length:ℝ) < (approx p a:ℝ) := by exact_mod_cast h
    have hp : 0 < evalFrom p a 0 := by linarith [bound.2]
    simp [hp,hp.not_gt]
  · have hc : (approx p a:ℝ) < -(p.length:ℝ) := by exact_mod_cast h'
    have hn : evalFrom p a 0 < 0 := by linarith [bound.1]
    simp [hn,hn.not_gt]
  · have hD := denom_pos
    have hpow := pow_pos hD p.length
    have hh := exact_identity p a
    rcases lt_trichotomy (exact p a) 0 with hn | he | hp
    · have hc : (exact p a:ℝ) < 0 := by exact_mod_cast hn
      have hv : evalFrom p a 0 < 0 := by
        by_contra! hg
        have hh' := (mul_neg_of_pos_of_neg hD hc)
        rw [hh] at hh'
        exact hh'.not_ge (mul_nonneg hpow.le hg)
      simp [Int.sign_eq_neg_one_of_neg hn,hv,hv.not_gt]
    · rw [he] at hh ⊢
      have hv : evalFrom p a 0 = 0 := by simpa [hpow.ne'] using hh.symm
      simp [hv]
    · have hc : 0 < (exact p a:ℝ) := by exact_mod_cast hp
      have hv : 0 < evalFrom p a 0 := by
        by_contra! hg
        have hh' := mul_pos hD hc
        rw [hh] at hh'
        exact hh'.not_ge (mul_nonpos_of_nonneg_of_nonpos hpow.le hg)
      simp [Int.sign_eq_one_of_pos hp,hv,hv.not_gt]

end LongCycle.Finite
