import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bits
import Lean.Elab.Tactic.Omega

namespace Bermond

/-- Charge of one prefix row; indices are one-based. -/
def rowCost (m g i b q c : ℕ) : ℕ := max (max (max 1 (m + 1 + q - i)) (g - b)) c - 1

def nextRank (b q : ℕ) : ℕ := b + if b ≤ q + 1 then 1 else 0

def remainingCost (tags : List ℕ) (mask : ℕ) : ℕ :=
  ((List.range tags.length).map fun j => if mask.testBit j then tags[j]! - 1 else 0).sum

/-- Two available tag slots; 2 denotes no placement. -/
def allowed (tags : List ℕ) (mask j : ℕ) : Bool :=
  decide (j = 2) || (decide (j < tags.length) && mask.testBit j)

def removeTag (mask j : ℕ) : ℕ := if j = 2 then mask else mask - 2^j

def cell (table : List (List ℕ)) (b mask : ℕ) : ℕ := ((table[b]?).getD [])[mask]?.getD 1000

def mkTable (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range 12).map fun b => (List.range 4).map (f b)

lemma cell_mk (f : ℕ → ℕ → ℕ) {b mask : ℕ} (hb : b < 12) (hm : mask < 4) :
    cell (mkTable f) b mask = f b mask := by
  simp [cell, mkTable, hb, hm]

/-- Every entry is at most every listed candidate. -/
lemma foldMin_le (xs : List ℕ) (a x : ℕ) (hx : x ∈ xs) :
    xs.foldr min a ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons h t ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left ..
    · exact (min_le_right ..).trans (ih hx)

/-- Tables are built backwards, each with only 12 ranks and 4 tag masks. -/
def table (m g : ℕ) (tags : List ℕ) (pure : Bool) (top : ℕ) : ℕ → List (List ℕ)
  | 0 => mkTable fun _ mask => remainingCost tags mask
  | k+1 =>
    let prev := table m g tags pure top k
    let i := top - k
    mkTable fun b mask =>
      ((List.range i).flatMap fun q =>
        (List.range 3).filterMap fun j =>
          if allowed tags mask j && (!pure || i != 2 || q == 1) then
            let c := if j = 2 then 0 else tags[j]!
            let c := if pure && i ≥ 3 && q == 0 then max c 2 else c
            some (rowCost m g i b q c + cell prev (nextRank b q) (removeTag mask j))
          else none).foldr min 1000

def charge (m g : ℕ) (tags : List ℕ := []) : ℕ :=
  cell (table m g tags false 11 11) 0 (2^tags.length - 1)

lemma table_step (m g : ℕ) (tags : List ℕ) (pure : Bool)
    (top k b mask q j : ℕ) (hb : b < 12) (hm : mask < 4)
    (hq : q < top-k) (hj : j < 3)
    (ha : (allowed tags mask j && (!pure || (top-k : ℕ) != 2 || q == 1)) = true) :
    let c := if j = 2 then 0 else tags[j]!
    let c := if pure && top-k ≥ 3 && q == 0 then max c 2 else c
    cell (table m g tags pure top (k+1)) b mask ≤
      rowCost m g (top-k) b q c + cell (table m g tags pure top k) (nextRank b q) (removeTag mask j) := by
  dsimp
  rw [table, cell_mk _ hb hm]
  apply foldMin_le
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_range.mpr hq, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  simp [ha]

/-- An abstract legal path through the prefix, together with the actual excess on its rows. -/
inductive Prefix (m g : ℕ) (tags : List ℕ) (pure : Bool) (top : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | done {b mask excess : ℕ} (hb : b < 12) (hm : mask < 4)
      (hex : remainingCost tags mask ≤ excess) : Prefix m g tags pure top 0 b mask excess
  | step {k b mask excess q j α : ℕ} (hb : b < 12) (hm : mask < 4)
      (hq : q < top-k) (hj : j < 3)
      (ha : (allowed tags mask j && (!pure || (top-k : ℕ) != 2 || q == 1)) = true)
      (hc : rowCost m g (top-k) b q
        (if pure && top-k ≥ 3 && q == 0 then max (if j = 2 then 0 else tags[j]!) 2
          else if j = 2 then 0 else tags[j]!) ≤ α)
      (tail : Prefix m g tags pure top k (nextRank b q) (removeTag mask j) excess) :
      Prefix m g tags pure top (k+1) b mask (α+excess)

/-- Soundness of the computed DP charge for every legal prefix, not just a table replay. -/
theorem prefix_lower_bound {m g : ℕ} {tags : List ℕ} {pure : Bool} {top k b mask excess : ℕ}
    (h : Prefix m g tags pure top k b mask excess) : cell (table m g tags pure top k) b mask ≤ excess := by
  induction h with
  | done hb hm hex =>
    rw [table, cell_mk _ hb hm]
    exact hex
  | step hb hm hq hj ha hc _ ih =>
    exact (table_step _ _ _ _ _ _ _ _ _ _ hb hm hq hj ha).trans (Nat.add_le_add hc ih)


def scanRank (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => nextRank (scanRank q i) (q i)

lemma scanRank_step (q : ℕ → ℕ) (i : ℕ) : scanRank q i ≤ scanRank q (i+1) := by
  simp [scanRank, nextRank]

lemma scanRank_mono (q : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : scanRank q a ≤ scanRank q b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a ≤ b
    · exact (ih h').trans (scanRank_step q b)
    · simp [show a = b+1 by omega]

/-- Greedy rank dominates the length of every qualifying earlier subsequence.
    Here list/rank indices are zero-based, so the condition is j ≤ q(pos j)+1. -/
theorem rank_of_subsequence (q pos : ℕ → ℕ) (k i : ℕ)
    (hinc : ∀ a < k, ∀ b < k, a < b → pos a < pos b)
    (hpos : ∀ j < k, pos j < i)
    (hel : ∀ j < k, j ≤ q (pos j) + 1) :
    k ≤ scanRank q i := by
  induction k generalizing i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have third : k ≤ scanRank q (pos k) :=
      ih (pos k)
        (fun a ha b hb hab => hinc a (by omega) b (by omega) hab)
        (fun j hj => hinc j (by omega) k (by omega) hj)
        (fun j hj => hel j (by omega))
    have fourth : k+1 ≤ scanRank q (pos k+1) := by
      rw [scanRank]
      unfold nextRank
      by_cases h : scanRank q (pos k) ≤ q (pos k)+1
      · simp only [if_pos h]
        omega
      · simp only [if_neg h]
        have := hel k (by omega)
        omega
    exact fourth.trans (scanRank_mono q (by have := hpos k (by omega); omega))

/-- Conversion from predecessor counts and the subsequence condition to the row bound. -/
theorem feedback_row_bound (q pos : ℕ → ℕ) (i m g k α c : ℕ)
    (hdegree : m ≤ α + (i - q i)) (hq : q i ≤ i)
    (hcycle : g ≤ α + k) (hα : 1 ≤ α) (hc : c ≤ α)
    (hinc : ∀ a < k, ∀ b < k, a < b → pos a < pos b)
    (hpos : ∀ j < k, pos j < i)
    (hel : ∀ j < k, j ≤ q (pos j) + 1) :
    rowCost m g (i+1) (scanRank q i) (q i) c ≤ α-1 := by
  have hr := rank_of_subsequence q pos k i hinc hpos hel
  apply Nat.sub_le_sub_right
  simp only [Nat.max_le]
  omega

def bound (m g a b : ℕ) (tags : List ℕ) : ℕ :=
  7*(a+b+3) - charge m g tags

def average (n m u : ℕ) : ℕ := 7+(7-m)*u/(n-u)

def cap (n m g : ℕ) : ℕ :=
  let u := 6*m+1
  let b := average n m u
  let b' := average n m (7*g)
  min (bound m g m b [m,b])
    (min (if 3*n > (16-m-g)*u+m*m then bound m g m 7 [m] else 1000)
      (min (bound m g g b' [b']) (bound m g g 7 [])))

theorem tagged_charges :
    [charge 3 3 [3], charge 4 4 [4,7], charge 5 5 [5,6],
     charge 5 5 [5,7], charge 6 6 [6,6]] = [3,11,15,16,22] := by native_decide

theorem diagonal_charges :
    [charge 3 3, charge 4 4, charge 5 5, charge 6 6, charge 7 7] =
      [3,7,13,21,31] := by native_decide

def pureCharge (top : ℕ) : ℕ := cell (table 5 5 [5,7] true top top) 0 3

theorem pure_source_charges :
    [pureCharge 2, pureCharge 3, pureCharge 4, pureCharge 5, pureCharge 6] =
      [10,12,14,15,16] := by native_decide

def survivor (n m g : ℕ) : Bool :=
  decide (m = g) &&
    (if n = 88 then decide (m ≤ 6)
     else if n = 89 then decide (4 ≤ m ∧ m ≤ 6)
     else if n = 90 ∨ n = 91 then decide (m = 4 ∨ m = 5)
     else if n = 92 then decide (m = 5)
     else false)

theorem cap_table_check :
    (List.range 32).all (fun i =>
      (List.range 5).all (fun j =>
        (List.range (j+1)).all (fun k =>
          decide (i+88 ≤ cap (i+88) (j+3) (k+3)) ==
            survivor (i+88) (j+3) (k+3)))) = true := by native_decide

theorem cap_table (n m g : ℕ) (hn : 88 ≤ n ∧ n < 120) (hmg : 3 ≤ g ∧ g ≤ m ∧ m ≤ 7) :
    n ≤ cap n m g ↔ survivor n m g = true := by
  have h := List.all_eq_true.mp cap_table_check (n-88) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h (m-3) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h (g-3) (List.mem_range.mpr (by omega))
  rw [show n-88+88 = n by omega, show m-3+3 = m by omega, show g-3+3 = g by omega] at h
  have he : decide (n ≤ cap n m g) = survivor n m g := beq_iff_eq.mp h
  simp [← he]

/-- Equation (1) follows from the two incidence bounds and the predecessor-set injection.
    Inputs are integer counts to retain the signed excess estimate. -/
theorem order_inequality (n m g u a E p : ℤ)
    (hE : E ≤ (8-g)*u-n)
    (hP : p ≤ 7*n-8*(n-u)-m*(u-a))
    (hinj : n-p ≤ E) :
    3*n ≤ (16-m-g)*u+m*a := by
  have he : E ≤ 8*u-g*u-n := by simpa [Int.sub_mul] using hE
  have hp : p ≤ 7*n-(8*n-8*u)-(m*u-m*a) := by simpa [Int.mul_sub] using hP
  rw [Int.sub_mul, Int.sub_mul]
  omega

/-- Summing excess over a feedback set and its acyclic remainder converts
    the verified abstract charge into the numerical cap. -/
theorem feedback_cap {m g a b size n total : ℕ} {tags : List ℕ}
    (h : Prefix m g tags false 11 11 0 (2^tags.length-1) total)
    (hcard : size ≤ a+b+3) (hsum : n+total ≤ 7*size) :
    n ≤ bound m g a b tags := by
  have hc : charge m g tags ≤ total := prefix_lower_bound h
  unfold bound
  omega


/-- Numerical incidence conditions for pairwise-intersecting local r-cycles.
    The first two inequalities are degree counts; the last is the overlap count. -/
def Family (n r s t d : ℤ) : Prop :=
  1 ≤ s ∧ s ≤ t ∧ t ≤ 6*r+1 ∧ 1 ≤ d ∧ d ≤ 7 ∧ d ≤ s ∧
  n ≤ (8-r)*t ∧ n ≤ s+(7-r)*t ∧
  s-1 ≤ r*(d-1) ∧ (d = 1 ∨ 2*(d-r)*(s-d) ≤ (d-2)*d*(6*r+1-t))

instance (n r s t d : ℤ) : Decidable (Family n r s t d) := by
  unfold Family
  infer_instance

def familyCases (n r : ℤ) : List (ℕ × ℕ × ℕ) :=
  (List.range 32).flatMap fun (t : ℕ) =>
    (List.range (t+1)).flatMap fun (s : ℕ) =>
      ((List.range 8).filter fun (d : ℕ) => decide (Family n r s t d)).map fun d => (s,t,d)

theorem family_cases_four :
    [familyCases 88 4, familyCases 89 4, familyCases 90 4, familyCases 91 4] =
      [[(22,22,7),(13,25,4)], [], [], []] := by native_decide

theorem family_cases_five :
    (List.range 8).all (fun i => familyCases (85+(i : ℤ)) 5 == []) = true := by
  native_decide

theorem family_mem {n r s t d : ℤ} (h : Family n r s t d) (ht : t < 32) :
    (s.toNat,t.toNat,d.toNat) ∈ familyCases n r := by
  rcases h with ⟨hs, hst, htr, hd, hd7, hds, a, b, c, e⟩
  have ht' : t.toNat < 32 := by omega
  have hst' : s.toNat < t.toNat+1 := by omega
  have hd' : d.toNat < 8 := by omega
  have hs' : ((s.toNat : ℕ) : ℤ) = s := by omega
  have htc : ((t.toNat : ℕ) : ℤ) = t := by omega
  have hdc : ((d.toNat : ℕ) : ℤ) = d := by omega
  unfold familyCases
  apply List.mem_flatMap.mpr
  refine ⟨t.toNat, List.mem_range.mpr ht', ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨s.toNat, List.mem_range.mpr hst', ?_⟩
  apply List.mem_map.mpr
  refine ⟨d.toNat, ?_, rfl⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hd', ?_⟩
  rw [hs', htc, hdc]
  exact decide_eq_true ⟨hs, hst, htr, hd, hd7, hds, a, b, c, e⟩

/-- The girth-five family cannot satisfy the overlap conditions at orders 85--92. -/
theorem girth_five_family_exclusion {n s t d : ℤ} (hn : 85 ≤ n ∧ n ≤ 92)
    (h : Family n 5 s t d) : False := by
  have ht : t < 32 := by have := h.2.2.1; omega
  let i := (n-85).toNat
  have hi : i < 8 := by dsimp [i]; omega
  have hin : 85+(i : ℤ) = n := by dsimp [i]; omega
  have hh := List.all_eq_true.mp family_cases_five i (List.mem_range.mpr hi)
  have he : familyCases (85+(i : ℤ)) 5 = [] := beq_iff_eq.mp hh
  rw [hin] at he
  have hm := family_mem h ht
  simp [he] at hm

#print axioms prefix_lower_bound
#print axioms rank_of_subsequence
#print axioms feedback_row_bound
#print axioms tagged_charges
#print axioms diagonal_charges
#print axioms pure_source_charges
#print axioms cap_table
#print axioms order_inequality
#print axioms feedback_cap
#print axioms family_cases_four
#print axioms girth_five_family_exclusion

end Bermond
