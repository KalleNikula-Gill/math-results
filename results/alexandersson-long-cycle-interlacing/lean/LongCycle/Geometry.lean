import LongCycle.CoefficientModel
import LongCycle.Reflection

noncomputable section
namespace LongCycle.Finite
open Polynomial
set_option exponentiation.threshold 512

def location (v : Point) : ℝ := -(v.1:ℝ)/v.2

theorem precedes_order {a b : Box} (h : precedes a b = true) (ha : 0 < a.2.2) (hb : 0 < b.1.2) :
    location a.2 ≤ location b.1 := by
  change decide (_ ≤ _) = true at h
  have h' := of_decide_eq_true h
  apply (div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)).2
  simp only [neg_mul,neg_le_neg_iff]
  exact_mod_cast h'

theorem inverse_quotient_root {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {t : ℝ}
    (ht : t ≠ 0) (hr : (normalizedE n k).IsRoot t) : (normalizedE n k).IsRoot t⁻¹ := by
  have h := reciprocal_eval n k (by omega) t ht
  rw [(shape_all_sizes n k hk hn).1] at h
  simp only [eval_mul,eval_X,show (normalizedE n k).eval t = 0 from hr,mul_zero] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht))).resolve_left (inv_ne_zero ht)

theorem central_quotient_root {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) (hodd : Odd n) :
    (normalizedE n k).IsRoot (-1) := by
  have h := reciprocal_eval n k (by omega) (-1) (by norm_num)
  rw [(shape_all_sizes n k hk hn).1] at h
  simp only [inv_neg,inv_one,hodd.neg_one_pow,eval_mul,eval_X,neg_one_mul,neg_neg] at h
  change (normalizedE n k).eval (-1) = 0
  linarith

theorem clipped_pos (br : Brackets) (i : ℕ) : 0 < (clipped br i).1 := by simp [clipped]
theorem clipped_upper (br : Brackets) (i : ℕ) : (clipped br i).2 < denominator := by
  have hd : 0 < denominator := by decide
  have h := min_le_left (denominator-1) (slot br i).2
  change min (denominator-1) (slot br i).2 < denominator
  omega

structure Encloses (p : ℝ[X]) (b : Box) : Prop where
  leftDen : 0 < b.1.2
  rightDen : 0 < b.2.2
  interior : ∃ x ∈ Set.Ioo (location b.1) (location b.2), p.IsRoot x

theorem row_encloses {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {r : Record}
    (hp : Represents r.p (E n k)) (hg : rowGeometry n r = true) (i : ℕ) (hi : i < n-2) :
    Encloses (normalizedE n k) (fullBox n r.br i) := by
  have hden : 0 < denominator := by decide
  have D : (0:ℝ) < denominator := by exact_mod_cast hden
  simp only [rowGeometry,Bool.and_eq_true] at hg
  have one (j : ℕ) (hj : j < half n) :
      let z := clipped r.br j
      z.1 < z.2 ∧ ∃ y ∈ Set.Ioo (-(z.2:ℝ)/denominator) (-(z.1:ℝ)/denominator),
          (normalizedE n k).IsRoot y := by
    have hs := every_spec.mp hg.1 j hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
    refine ⟨hs.1,?_⟩
    rw [← represents_quotient hp]
    exact checked_gap_root _ _ _ hs.1 (clipped_upper r.br j).le hs.2
  unfold fullBox
  split
  next hf =>
    let z := clipped r.br (half n-1-i)
    obtain ⟨hlu,y,hy,hr⟩ := one (half n-1-i) (by omega)
    change y ∈ Set.Ioo (-(z.2:ℝ)/denominator) (-(z.1:ℝ)/denominator) at hy
    have hl : 0 < z.1 := clipped_pos _ _
    have hu : 0 < z.2 := hl.trans hlu
    refine ⟨hl,hu,y⁻¹,?_,?_⟩
    · have hl' : (0:ℝ) < z.1 := by exact_mod_cast hl
      have hu' : (0:ℝ) < z.2 := by exact_mod_cast hu
      have hneg := div_neg_of_neg_of_pos (neg_neg_of_pos hl') D
      have hneg' := div_neg_of_neg_of_pos (neg_neg_of_pos hu') D
      have hyneg := hy.2.trans hneg
      have lo := (inv_lt_inv_of_neg hneg hyneg).2 hy.2
      have up := (inv_lt_inv_of_neg hyneg hneg').2 hy.1
      change -(denominator:ℝ)/z.1 < y⁻¹ ∧ y⁻¹ < -(denominator:ℝ)/z.2
      simpa [inv_div,neg_div,div_neg] using And.intro lo up
    · apply inverse_quotient_root hk hn _ hr
      exact (hy.2.trans (div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hl)) D)).ne
  next hf =>
    split
    next hnear =>
      obtain ⟨_,y,hy,hr⟩ := one (i-(n-2-half n)) (by dsimp [half] at *; omega)
      exact ⟨hden,hden,y,hy,hr⟩
    next hmid =>
      have hodd : Odd n := ⟨n/2,by dsimp [half] at *; omega⟩
      refine ⟨by decide,by decide, -1,?_, central_quotient_root hk hn hodd⟩
      change -(denominator:ℝ)/(denominator-1:ℕ) < -1 ∧ (-1:ℝ) < -((denominator-1:ℕ):ℝ)/denominator
      have df : 1 < (denominator:ℝ) := by norm_num [denominator]
      rw [Nat.cast_sub (by decide : 1 ≤ denominator),Nat.cast_one]
      constructor
      · apply (div_lt_iff₀ (by linarith)).2; linarith
      · apply (lt_div_iff₀ D).2; linarith

theorem strict_of_adjacent {d : ℕ} (a : Fin d → ℝ)
    (adj : ∀ i j : Fin d, i.val+1=j.val → a i < a j) : StrictMono a := by
  cases d with
  | zero => exact fun i => Fin.elim0 i
  | succ d => exact Fin.strictMono_iff_lt_succ.mpr fun i => adj i.castSucc i.succ rfl

theorem fullRoots_cast {e d : ℕ} {p : ℝ[X]} {b : Fin e → ℝ} (h : e=d) (hb : FullRoots p b) :
    FullRoots p (fun j : Fin d => b (Fin.cast h.symm j)) := by subst d; exact hb

theorem roots_of_record {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {r : Record}
    (hp : Represents r.p (E n k)) (hg : rowGeometry n r = true) :
    ∃ a : Fin (n-2) → ℝ, FullRoots (normalizedE n k) a ∧
      ∀ i : Fin (n-2), a i ∈ Set.Ioo (location (fullBox n r.br i).1) (location (fullBox n r.br i).2) := by
  have he := fun i : Fin (n-2) => row_encloses hk hn hp hg i.val i.isLt
  choose a ha hr using fun i => (he i).interior
  have hsteps := (show _ ∧ _ by simpa only [rowGeometry,Bool.and_eq_true] using hg).2
  have hm : StrictMono a := by
    apply strict_of_adjacent
    intro i j hij
    have h := every_spec.mp hsteps i (by omega)
    rw [hij] at h
    exact ((ha i).2.trans_le (precedes_order h (he i).rightDen (he j).leftDen)).trans (ha j).1
  have hshape := shape_all_sizes n k hk hn
  exact ⟨a,exhaust_roots hshape.2.2.2.ne_zero hshape.2.2.1 a hm hr,ha⟩

theorem certified_pair {N n k : ℕ} {s rows : Array Record} (hk : 3 ≤ k) (hn : 2*k-1 ≤ n) (hN : n<N)
    (hs : seedsValid N s = true) (hrows : rowsValid N k s rows = true) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  have en (m : ℕ) (hlo : 2*k-1 ≤ m) (hhi : m ≤ N) : rowGeometry m (slot rows m) = true := by
    have h := every_spec.mp hrows m (by omega)
    simp only [Bool.and_eq_true,if_pos hlo] at h
    exact h.1.2
  have geo := every_spec.mp hrows n (by omega)
  simp only [Bool.and_eq_true,if_pos hn,decide_eq_true hn,decide_eq_true hN,Bool.true_and,if_true] at geo
  have ga := en n hn hN.le
  have gb := en (n+1) (by omega) (by omega)
  have pa := rows_model hs hk hrows n hN.le
  have pb := rows_model hs hk hrows (n+1) (by omega)
  obtain ⟨a,ha,ha'⟩ := roots_of_record hk (by omega) pa ga
  obtain ⟨b,hb,hb'⟩ := roots_of_record hk (by omega) pb gb
  have hd : n+1-2 = n-2+1 := by omega
  let B := fun j : Fin (n-2+1) => b (Fin.cast hd.symm j)
  have hB : FullRoots (normalizedE (n+1) k) B := fullRoots_cast hd hb
  refine ⟨a,B,ha,hB,?_,?_⟩
  · intro j
    have h := (hb' (Fin.cast hd.symm j)).2
    exact h.trans_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · intro i
    have hab := every_spec.mp geo.2 i i.isLt
    simp only [Bool.and_eq_true] at hab
    have enA := row_encloses hk (by omega) pa ga i i.isLt
    have enB := row_encloses hk (by omega) pb gb i.val (by omega)
    have enC := row_encloses hk (by omega) pb gb (i.val+1) (by omega)
    exact ⟨((hb' (Fin.cast hd.symm i.castSucc)).2.trans_le
      (precedes_order hab.1 enB.rightDen enA.leftDen)).trans (ha' i).1,
      ((ha' i).2.trans_le (precedes_order hab.2 enA.rightDen enC.leftDen)).trans
        (hb' (Fin.cast hd.symm i.succ)).1⟩

end LongCycle.Finite
