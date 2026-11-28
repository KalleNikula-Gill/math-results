import Mathlib.Data.List.Sort
import Mathlib.Data.List.Induction
import Lean.Elab.Tactic.Omega

set_option warningAsError true

namespace CRIMNine

/-- A block `(a,b)` represents `H^(a+1) V^(b+1)`.
Widths of rows are in increasing order, with multiplicity `b+1`. -/
abbrev Blocks := List (ℕ × ℕ)

def swap (p : ℕ × ℕ) : ℕ × ℕ := (p.2,p.1)

def transpose (w : Blocks) : Blocks := w.reverse.map swap

@[simp] theorem swap_swap (p : ℕ × ℕ) : swap (swap p) = p := by cases p; rfl

@[simp] theorem transpose_transpose (w : Blocks) : transpose (transpose w) = w := by
  simp [transpose, List.map_reverse, List.map_map, Function.comp_def]

def widths (n : ℕ) : Blocks → List ℕ
  | [] => []
  | (a,_)::w => (n+a+1) :: widths (n+a+1) w

def rowMult : Blocks → ℕ → ℕ
  | [], _ => 0
  | (a,b)::w, j => if j < a+1 then 0 else if j = a+1 then b+1 else rowMult w (j-(a+1))

def rowsAtLeast : Blocks → ℕ → ℕ
  | [], _ => 0
  | (a,b)::w, j => (if j ≤ a+1 then b+1 else 0) + rowsAtLeast w (j-(a+1))

/-- The multiplicity at width `j` is the fall in conjugate column height
from column `j` to column `j+1`. -/
theorem rowMult_eq_sub (w : Blocks) (j : ℕ) (hj : 0 < j) :
    rowMult w j = rowsAtLeast w j - rowsAtLeast w (j+1) := by
  induction w generalizing j with
  | nil => simp [rowMult,rowsAtLeast]
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    by_cases hlt : j < a+1
    · have hc : j+1 ≤ a+1 := by omega
      simp [rowMult,rowsAtLeast,hlt, hc, Nat.le_of_lt hlt,
        Nat.sub_eq_zero_of_le hc,Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)]
    · by_cases heq : j = a+1
      · subst j
        have hzero : a+1-(a+1)=0 := by omega
        have hone : a+1+1-(a+1)=1 := by omega
        have hbase : rowsAtLeast w 0 = rowsAtLeast w 1 := by
          cases w with
          | nil => rfl
          | cons p w =>
            rcases p with ⟨x,y⟩
            simp [rowsAtLeast, show 1 ≤ x+1 by omega, show 1-(x+1)=0 by omega]
        simp [rowMult, rowsAtLeast, hzero, hone, hbase, show ¬a+1 ≤ a by omega]
      · have hgt : a+1 < j := by omega
        have hadd : j+1-(a+1) = j-(a+1)+1 := by omega
        simpa [rowMult,rowsAtLeast,hlt,heq, show ¬j ≤ a+1 by omega,
          show ¬j+1 ≤ a+1 by omega, hadd] using ih (j-(a+1)) (by omega)

theorem rowsAtLeast_antitone_step (w : Blocks) (j : ℕ) :
    rowsAtLeast w (j+1) ≤ rowsAtLeast w j := by
  induction w generalizing j with
  | nil => simp [rowsAtLeast]
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    by_cases hlt : j < a+1
    · have hc : j+1 ≤ a+1 := by omega
      simp [rowsAtLeast,hc,Nat.le_of_lt hlt,Nat.sub_eq_zero_of_le hc,
        Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)]
    · have hadd : j+1-(a+1) = j-(a+1)+1 := by omega
      have hi := ih (j-(a+1))
      simp only [rowsAtLeast,hadd]
      split <;> split <;> omega

/-- Parity of every padded row length and every corresponding column height. -/
def ShapeParity (w : Blocks) : Prop :=
  ∀ j > 0, rowsAtLeast w j % 2 = rowsAtLeast (transpose w) j % 2

/-- Parity of row and column multiplicities, indexed by width or height. -/
def MultiplicityParity (w : Blocks) : Prop :=
  ∀ j > 0, rowMult w j % 2 = rowMult (transpose w) j % 2

theorem shapeParity_implies_multiplicityParity (w : Blocks) (h : ShapeParity w) :
    MultiplicityParity w := by
  intro j hj
  rw [rowMult_eq_sub _ _ hj, rowMult_eq_sub _ _ hj]
  have h₀ := h j hj
  have h₁ := h (j+1) (by omega)
  have hl := rowsAtLeast_antitone_step w j
  have hr := rowsAtLeast_antitone_step (transpose w) j
  omega


def L (p : ℕ × ℕ) : Bool := p.1 == 0 && p.2 % 2 == 0
def R (p : ℕ × ℕ) : Bool := p.2 == 0 && p.1 % 2 == 0

def run (p : ℕ × ℕ → Bool) : Blocks → ℕ
  | [] => 0
  | x::w => if p x then run p w + 1 else 0

def Covered (w : Blocks) : Prop := w.length ≤ run L w + run R w.reverse

theorem run_le (p) (w : Blocks) : run p w ≤ w.length := by
  induction w with
  | nil => simp [run]
  | cons x w ih => simp only [run,List.length_cons]; split <;> omega

set_option linter.unnecessarySeqFocus false in
theorem run_snoc (t) (v : Blocks) (p : ℕ × ℕ) :
    run t (v ++ [p]) = if run t v = v.length ∧ t p = true then v.length+1 else run t v := by
  induction v with
  | nil => simp [run]
  | cons x v ih =>
    cases h : t x <;> simp [run,h,ih] <;> split <;> simp_all

@[simp] theorem L_swap (p) : L (swap p) = R p := by cases p; rfl

@[simp] theorem R_swap (p) : R (swap p) = L p := by cases p; rfl

theorem run_map_swap (w : Blocks) : run L (w.map swap) = run R w := by
  induction w <;> simp_all [run]

theorem covered_symm_iff (w : Blocks) (hs : transpose w = w) :
    Covered w ↔ w.length ≤ 2 * run L w := by
  have hr : run L w = run R w.reverse := by
    rw [← run_map_swap]
    exact congrArg (run L) hs.symm
  unfold Covered
  omega

/-- Odd stacks in block coordinates.  The center `(0,0)` is the single cell.
An outer layer `(0,2*d), …, (2*d,0)` sets the new side to the old side
plus `2*d+2`, precisely the positive even side increase of a defined odd hook. -/
inductive OddStack : Blocks → Prop
  | center : OddStack [(0,0)]
  | layer (d : ℕ) {w : Blocks} : OddStack w → OddStack ((0,2*d)::(w ++ [(2*d,0)]))

theorem covered_layer (p : ℕ × ℕ) (v : Blocks) (h : L p = true) :
    v.length + 2 ≤ 2 * run L (p::(v++[swap p])) ↔ v.length ≤ 2 * run L v := by
  simp only [run, h, if_true, run_snoc]
  split <;> rename_i hs
  · have he := hs.1
    omega
  · omega

theorem stack_structural (w : Blocks) :
    OddStack w ↔ transpose w = w ∧ Covered w ∧ w.length % 2 = 1 := by
  constructor
  · intro h
    induction h with
    | center => exact ⟨rfl, by change 1 ≤ 1+1; omega, rfl⟩
    | @layer d v hv ih =>
      obtain ⟨hs,hc,ho⟩ := ih
      have hst : transpose ((0,2*d)::(v++[(2*d,0)])) = ((0,2*d)::(v++[(2*d,0)])) := by
        simpa [transpose,List.reverse_cons,List.reverse_append,List.map_append,swap,List.append_assoc] using hs
      refine ⟨hst,(covered_symm_iff _ hst).2 ?_,by simp; omega⟩
      simpa [swap] using (covered_layer (0,2*d) v (by simp [L])).2
        ((covered_symm_iff _ hs).1 hc)
  · induction hn : w.length using Nat.strongRecOn generalizing w with
    | ind n ih =>
      rintro ⟨hs,hc,ho⟩
      cases w with
      | nil => simp at hn; omega
      | cons p w =>
        cases w using List.reverseRecOn with
        | nil =>
          have hp : swap p = p := by simpa [transpose] using hs
          have hl : L p = true := by
            have hh := (covered_symm_iff _ hs).1 hc
            cases he : L p <;> simp [run,he] at hh ⊢
          rcases p with ⟨a,b⟩
          simp [swap] at hp
          simp [L] at hl
          obtain ⟨rfl,_⟩ := hl
          rw [hp.1]
          exact OddStack.center
        | append_singleton v q _ =>
          have eq := hs
          simp [transpose,List.reverse_cons,List.reverse_append,List.map_append] at eq
          obtain ⟨hq,hbody⟩ := eq
          have hpq : q = swap p := by rw [←hq,swap_swap]
          subst q
          have hst : transpose v = v := by simpa [transpose] using hbody
          have hh := (covered_symm_iff _ hs).1 hc
          have hl : L p = true := by
            cases he : L p <;> simp [run,he] at hh ⊢
          have hvc : Covered v := (covered_symm_iff _ hst).2
            ((covered_layer p v hl).1 (by simpa using hh))
          have hv : OddStack v := ih v.length (by simp at hn; omega) v rfl
            ⟨hst,hvc,by simp at hn; omega⟩
          rcases p with ⟨a,b⟩
          simp [L] at hl
          obtain ⟨rfl,he⟩ := hl
          have hb : b = 2 * (b / 2) := by omega
          convert OddStack.layer (b/2) hv using 1; simp [swap]; omega


def OddExp (p : ℕ × ℕ) : Prop := p.1 % 2 = 0 ∧ p.2 % 2 = 0

theorem get_of_lt_run {t} {w : Blocks} {i : ℕ} (h : i < run t w) :
    t (w[i]'(Nat.lt_of_lt_of_le h (run_le t w))) = true := by
  induction w generalizing i with
  | nil => simp [run] at h
  | cons x w ih =>
    cases he : t x with
    | false => simp [run,he] at h
    | true =>
      cases i with
      | zero => exact he
      | succ i => exact ih (by simp [run,he] at h; omega)

theorem covered_even_parameters {w : Blocks} (h : Covered w) :
    ∀ p ∈ w, OddExp p := by
  intro p hp
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
  by_cases hl : i < run L w
  · have ht := get_of_lt_run hl
    rw [he] at ht
    rcases p with ⟨a,b⟩
    simp [L] at ht
    simp [OddExp,ht.1,ht.2]
  · have hr : w.length-1-i < run R w.reverse := by unfold Covered at h; omega
    have ht := get_of_lt_run hr
    rw [List.getElem_reverse] at ht
    have hei : w.length - 1 - (w.length - 1 - i) = i := by omega
    simp only [hei,he] at ht
    rcases p with ⟨a,b⟩
    simp [R] at ht
    simp [OddExp,ht.1,ht.2]

theorem widths_gt {w : Blocks} {n j : ℕ} (h : j ∈ widths n w) : n < j := by
  induction w generalizing n with
  | nil => simp [widths] at h
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    simp only [widths,List.mem_cons] at h
    rcases h with h|h
    · omega
    · have := ih h
      omega

theorem widths_sorted (w : Blocks) (n : ℕ) : (widths n w).Pairwise (· < ·) := by
  induction w generalizing n with
  | nil => simp [widths]
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    exact List.pairwise_cons.mpr ⟨fun _ h => widths_gt h,ih _⟩

theorem widths_support (w : Blocks) (h : ∀ p ∈ w, OddExp p) (n j : ℕ) :
    j ∈ widths n w ↔ n < j ∧ rowMult w (j-n) % 2 = 1 := by
  induction w generalizing n j with
  | nil => simp [widths,rowMult]
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    have hb := (h (a,b) (by simp)).2
    have hw : ∀ p ∈ w, OddExp p := fun p hp => h p (by simp [hp])
    simp only [widths,List.mem_cons,ih hw,rowMult]
    by_cases hl : j-n < a+1
    · rw [if_pos hl]
      constructor
      · rintro (hh|⟨hh,_⟩) <;> omega
      · simp
    · rw [if_neg hl]
      by_cases he : j-n = a+1
      · rw [if_pos he]
        have hmod : (b+1)%2=1 := by omega
        simp only [hmod, and_true]
        constructor
        · rintro (hh|⟨hh,_⟩) <;> omega
        · intro; exact Or.inl (by omega)
      · rw [if_neg he]
        have hj : n+a+1 < j := by omega
        have heq : j - (n+a+1) = j-n-(a+1) := by omega
        simp [hj,heq,show j ≠ n+a+1 by omega, show n < j by omega]

theorem widths_determine_horizontal {w v : Blocks} (n : ℕ)
    (h : widths n w = widths n v) : w.map Prod.fst = v.map Prod.fst := by
  induction w generalizing v n with
  | nil => cases v <;> simp_all [widths]
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    cases v with
    | nil => simp [widths] at h
    | cons q v =>
      rcases q with ⟨c,d⟩
      simp only [widths,List.cons.injEq] at h
      have he : a = c := by omega
      subst c
      simp [ih _ h.2]

theorem parity_and_cover_force_transpose (w : Blocks) (hp : MultiplicityParity w) (hc : Covered w) :
    transpose w = w := by
  have hw := covered_even_parameters hc
  have ht : ∀ p ∈ transpose w, OddExp p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h := hw q (List.mem_reverse.mp hq)
    exact ⟨h.2,h.1⟩
  have hws : widths 0 w = widths 0 (transpose w) := by
    apply List.Sorted.eq_of_mem_iff (widths_sorted w 0) (widths_sorted (transpose w) 0)
    intro j
    rw [widths_support _ hw, widths_support _ ht]
    simp only [Nat.sub_zero]
    exact and_congr_right (fun hj => by rw [hp j hj])
  have hh := widths_determine_horizontal 0 hws
  have hv : w.map Prod.snd = (transpose w).map Prod.snd := by
    have hr := congrArg List.reverse hh
    simpa [transpose,List.map_map,Function.comp_def,swap] using hr.symm
  apply List.ext_getElem
  · simpa using congrArg List.length hh.symm
  · intro i h₁ h₂
    have h₁' : i < ((transpose w).map Prod.fst).length := by simpa
    apply Prod.ext
    · simpa using (List.getElem_of_eq hh.symm h₁')
    · have e := List.getElem_of_eq hv.symm (i := i) (by simpa); simpa only [List.getElem_map] using e


theorem rowMult_one (a b : ℕ) (w : Blocks) :
    rowMult ((a,b)::w) 1 % 2 = 1 ↔ L (a,b) = true := by
  cases a with
  | zero => simp [rowMult,L]; omega
  | succ a => simp [rowMult,L]

theorem run_of_multiplicity_eq (w v : Blocks)
    (h : ∀ j > 0, rowMult w j % 2 = rowMult v j % 2) : run L w = run L v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons p v =>
      rcases p with ⟨a,b⟩
      have ho := h 1 (by decide)
      have hn : L (a,b) ≠ true := fun hl => by
        have hm := (rowMult_one a b v).mpr hl
        rw [hm] at ho; simp [rowMult] at ho
      simp [run,hn]
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    cases v with
    | nil =>
      have ho := h 1 (by decide)
      have hn : L (a,b) ≠ true := fun hl => by
        have hm := (rowMult_one a b w).mpr hl
        rw [hm] at ho; simp [rowMult] at ho
      simp [run,hn]
    | cons q v =>
      rcases q with ⟨c,d⟩
      have he : L (a,b) = L (c,d) := by
        apply Bool.eq_iff_iff.mpr
        rw [← rowMult_one, ← rowMult_one, h 1 (by decide)]
      simp only [run,he]
      split <;> rename_i hL
      · have hA : L (a,b) = true := he.trans hL
        simp only [L,Bool.and_eq_true,beq_iff_eq] at hA hL
        obtain ⟨rfl,_⟩ := hA
        obtain ⟨rfl,_⟩ := hL
        congr 1
        apply ih
        intro j hj
        have hm := h (j+1) (by omega)
        simpa [rowMult, show ¬ j+1 < 1 by omega, show j+1 ≠ 1 by omega, show j ≠ 0 by omega] using hm
      · rfl

def peelCount (w : Blocks) : ℕ := min w.length (run L w + run R w.reverse)

/-- The manuscript's specialization of the normal-play peel criterion.
No outcome checker is assumed inside this purely structural equivalence. -/
theorem parity_peel_iff_stack (w : Blocks) (hp : ShapeParity w) :
    peelCount w % 2 = 1 ↔ OddStack w := by
  have hm := shapeParity_implies_multiplicityParity w hp
  have hr := run_of_multiplicity_eq _ _ hm
  change run L w = run L (w.reverse.map swap) at hr
  rw [run_map_swap] at hr
  unfold peelCount
  constructor
  · intro h
    have hc : Covered w := by unfold Covered; omega
    have hs := parity_and_cover_force_transpose w hm hc
    apply (stack_structural w).mpr
    exact ⟨hs,hc,by unfold Covered at hc; rw [Nat.min_eq_left hc] at h; exact h⟩
  · intro hs
    obtain ⟨_,hc,ho⟩ := (stack_structural w).mp hs
    unfold Covered at hc
    rwa [Nat.min_eq_left hc]


/-- Explicit positive row widths of the partition, smallest first. -/
def rowsFrom (n : ℕ) : Blocks → List ℕ
  | [] => []
  | (a,b)::w => List.replicate (b+1) (n+a+1) ++ rowsFrom (n+a+1) w

def totalH (w : Blocks) : ℕ := (w.map fun p => p.1+1).sum
def totalV (w : Blocks) : ℕ := (w.map fun p => p.2+1).sum

theorem rows_length (w : Blocks) (n : ℕ) : (rowsFrom n w).length = totalV w := by
  induction w generalizing n with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    simp [rowsFrom,totalV,ih]

theorem rows_count (w : Blocks) (n j : ℕ) :
    ((rowsFrom n w).filter (fun a => decide (j ≤ a))).length = rowsAtLeast w (j-n) := by
  induction w generalizing n j with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    have he : j-(n+a+1) = j-n-(a+1) := by omega
    have hl : (j ≤ n+a+1) ↔ (j-n ≤ a+1) := by omega
    by_cases hj : j ≤ n+a+1
    · simp [rowsFrom,hj,hl.mp hj,rowsAtLeast,ih,he]
    · simp [rowsFrom,hj,show ¬(j-n ≤ a+1) from fun h => hj (hl.mpr h),
        rowsAtLeast,ih,he]

theorem rowsAtLeast_one (w : Blocks) : rowsAtLeast w 1 = totalV w := by
  rw [← rows_length w 0]
  have h : ∀ x ∈ rowsFrom 0 w, 1 ≤ x := by
    suffices ∀ n x : ℕ, x ∈ rowsFrom n w → 1 ≤ x by intro x hx; exact this 0 x hx
    induction w with
    | nil => simp [rowsFrom]
    | cons p w ih =>
      rcases p with ⟨a,b⟩
      intro n x hx
      simp [rowsFrom] at hx
      rcases hx with hx|hx
      · omega
      · exact ih _ _ hx
  have he : (rowsFrom 0 w).filter (fun x => decide (1 ≤ x)) = rowsFrom 0 w :=
    List.filter_eq_self.mpr (fun x hx => by simpa using h x hx)
  simpa [he] using (rows_count w 0 1).symm

theorem rows_append (w v : Blocks) (n : ℕ) :
    rowsFrom n (w++v) = rowsFrom n w ++ rowsFrom (n+totalH w) v := by
  induction w generalizing n with
  | nil => simp [rowsFrom,totalH]
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    simp [rowsFrom,ih,totalH,List.append_assoc,Nat.add_assoc]

@[simp] theorem totalH_transpose (w : Blocks) : totalH (transpose w) = totalV w := by
  simp [totalH,totalV,transpose,List.map_map,Function.comp_def,swap]

theorem shapeParity_even_boundary (w : Blocks) (h : ShapeParity w) :
    (totalH w + totalV w) % 2 = 0 := by
  have hp := h 1 (by decide)
  have hh : totalV (transpose w) = totalH w := by
    rw [← totalH_transpose, transpose_transpose]
  rw [rowsAtLeast_one,rowsAtLeast_one,hh] at hp
  omega

/-- Left-to-right heights of all columns, computed from horizontal run
lengths and the number of rows extending to each run. -/
def colHeights : Blocks → List ℕ
  | [] => []
  | (a,b)::w => List.replicate (a+1) (b+1+totalV w) ++ colHeights w

theorem columns_are_transposed_rows (w : Blocks) :
    rowsFrom 0 (transpose w) = (colHeights w).reverse := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    have h : transpose ((a,b)::w) = transpose w ++ [(b,a)] := by
      simp [transpose,List.reverse_cons,List.map_append,swap]
    rw [h, rows_append, totalH_transpose, ih]
    simp [rowsFrom,colHeights,List.reverse_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- The one-indexed padded heights agree with the explicit column list. -/
theorem padded_colHeights (w : Blocks) (j : ℕ) :
    (colHeights w)[j]?.getD 0 = rowsAtLeast w (j+1) := by
  induction w generalizing j with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    cases Nat.lt_or_ge j (a+1) with
    | inl h =>
      have hc : j+1 ≤ a+1 := by omega
      have hbase : rowsAtLeast w 0 = rowsAtLeast w 1 := by
        cases w with
        | nil => rfl
        | cons q w =>
          rcases q with ⟨c,d⟩
          simp [rowsAtLeast,show 1 ≤ c+1 by omega,show 1-(c+1)=0 by omega]
      simp [colHeights,List.getElem?_append_left (l₁ := List.replicate (a+1) (b+1+totalV w)) (i := j) (by simpa using h),h,rowsAtLeast,hc,
        Nat.sub_eq_zero_of_le hc,hbase,rowsAtLeast_one]
    | inr h =>
      have hnot : ¬j+1 ≤ a+1 := by omega
      have hsub : j+1-(a+1) = j-(a+1)+1 := by omega
      simp [colHeights,List.getElem?_append_right (l₁ := List.replicate (a+1) (b+1+totalV w)) (i := j) (by simpa using h),rowsAtLeast,hnot,hsub,ih]


theorem rows_offset (w : Blocks) (n k : ℕ) :
    rowsFrom (k+n) w = (rowsFrom n w).map (k+·) := by
  induction w generalizing n with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    simp [rowsFrom,List.map_append,ih,Nat.add_assoc]

/-- Literal row operation when stacking a larger odd hook around an interior:
add the left column, fill the remaining lower rows, and restore the top row. -/
theorem rows_of_odd_hook_layer (d : ℕ) (w : Blocks) :
    rowsFrom 0 ((0,2*d)::(w++[(2*d,0)])) =
      List.replicate (2*d+1) 1 ++ (rowsFrom 0 w).map (1+·) ++ [totalH w+2*d+2] := by
  simp [rowsFrom,rows_append,List.append_assoc,← rows_offset]
  omega

#print axioms rowMult_eq_sub
#print axioms shapeParity_implies_multiplicityParity
#print axioms stack_structural
#print axioms parity_and_cover_force_transpose
#print axioms parity_peel_iff_stack
#print axioms shapeParity_even_boundary
#print axioms rows_count
#print axioms columns_are_transposed_rows
#print axioms padded_colHeights
#print axioms rows_of_odd_hook_layer
end CRIMNine
