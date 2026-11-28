import LongCycle.Coordinate
import LongCycle.SignCriterion

noncomputable section
namespace LongCycle
open Polynomial Filter
open scoped Topology

/-- Two exterior sites, the reflection of the positive-coordinate roots, and
the center when the lower size is odd, all in increasing coordinate order. -/
private def reflectedSite (n : ℕ) (s : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < n/2 then -s i else if n-1-i < n/2 then s (n-1-i) else 0

private theorem reflectedSite_step {n : ℕ} {s : ℕ → ℝ}
    (hp : ∀ j < n/2, 0 < s j) (hd : ∀ j, j+1 < n/2 → s (j+1) < s j)
    {i : ℕ} (hi : i+1 < n) : reflectedSite n s i < reflectedSite n s (i+1) := by
  unfold reflectedSite
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first | omega | apply neg_lt_neg; exact hd i (by omega) |
    exact (neg_neg_of_pos (hp _ (by omega))).trans (hp _ (by omega)) |
    exact neg_neg_of_pos (hp _ (by omega)) | exact hp _ (by omega) |
    (have he : n-1-i = (n-1-(i+1))+1 := by omega
     rw [he]
     exact hd _ (by omega))

private theorem reflectedSite_root {n k : ℕ} {s : ℕ → ℝ} (hk : 2 ≤ k)
    (hr : ∀ j, 0 < j → j < n/2 → scaledValue n k (s j) = 0)
    {i : ℕ} (hl : 0 < i) (hu : i+1 < n) : scaledValue n k (reflectedSite n s i) = 0 := by
  unfold reflectedSite
  split_ifs with ha hb
  · rw [scaled_reflection n k hk,hr i hl ha,mul_zero]
  · exact hr _ (by omega) hb
  · have ho : Odd n := ⟨i,by omega⟩
    have hx := scaled_reflection n k hk 0
    rw [neg_zero,ho.neg_one_pow,neg_one_mul] at hx
    linarith

private theorem add_even_sign (a b : ℕ) : (-1:ℝ)^(a+2*b) = (-1:ℝ)^a := by
  simp [pow_add,pow_mul]

private theorem reflectedSite_sign {n k : ℕ} {s : ℕ → ℝ} (hk : 2 ≤ k)
    (hs : ∀ j < n/2, 0 < (-1:ℝ)^(j+1) * scaledValue (n+1) k (s j))
    (hc : Odd n → 0 < (-1:ℝ)^(n/2+1) * scaledValue (n+1) k 0)
    {i : ℕ} (hi : i < n) : 0 < (-1:ℝ)^(n+i) * scaledValue (n+1) k (reflectedSite n s i) := by
  unfold reflectedSite
  split_ifs with ha hb
  · rw [scaled_reflection _ _ hk,←mul_assoc,←pow_add,
        show n+i+(n+1) = i+1+2*n by omega,add_even_sign]
    exact hs _ ha
  · rw [show n+i = (n-1-i+1)+2*i by omega,add_even_sign]
    exact hs _ hb
  · have ho : Odd n := ⟨i,by omega⟩
    rw [show n+i = (n/2+1)+2*i by omega,add_even_sign]
    exact hc ho

private theorem eval_gap_of_scaled {m k : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) {a b : ℝ}
    (h : scaledValue m k a * scaledValue m k b < 0) :
    (normalizedE m k).eval (negativeCoordinate a) * (normalizedE m k).eval (negativeCoordinate b) < 0 := by
  let f := fun z => negativeCoordinate z / (1-negativeCoordinate z)^m
  have negf (z : ℝ) : f z < 0 := by
    have t : negativeCoordinate z < 0 := neg_neg_of_pos (Real.exp_pos _)
    exact div_neg_of_neg_of_pos t (pow_pos (by linarith) _)
  have eqn (z : ℝ) : scaledValue m k z = f z * (normalizedE m k).eval (negativeCoordinate z) := by
    change (realE m k).eval (negativeCoordinate z)/(1-negativeCoordinate z)^m = _
    rw [(shape_all_sizes _ _ hk hm).1,eval_mul,eval_X]
    dsimp only [f]
    ring
  rw [eqn,eqn,mul_mul_mul_comm] at h
  exact ((mul_neg_iff.mp h).resolve_right (fun hh =>
    (mul_pos_of_neg_of_neg (negf a) (negf b)).not_gt hh.1)).2

/-- A half-row of positive-coordinate roots, with alternating upper-row
signs, proves strict interlacing on the whole negative real axis.
Index zero of s is an exterior site beyond all the indicated roots. -/
theorem interlacing_of_positive_sites {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (s : ℕ → ℝ) (hp : ∀ j < n/2, 0 < s j)
    (hd : ∀ j, j+1 < n/2 → s (j+1) < s j)
    (hr : ∀ j, 0 < j → j < n/2 → scaledValue n k (s j) = 0)
    (hs : ∀ j < n/2, 0 < (-1:ℝ)^(j+1) * scaledValue (n+1) k (s j))
    (hc : Odd n → 0 < (-1:ℝ)^(n/2+1) * scaledValue (n+1) k 0) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  let sites := fun i : Fin (n-2+2) => negativeCoordinate (reflectedSite n s i)
  have hm : StrictMono sites := Fin.strictMono_iff_lt_succ.mpr fun i =>
    coordinate_strictMono (reflectedSite_step hp hd (i := i.val) (by omega))
  have p := shape_all_sizes n k hk hkn
  have q := shape_all_sizes (n+1) k hk (by omega)
  apply pair_of_alternating_values sites hm (le_of_lt (neg_neg_of_pos (Real.exp_pos _)))
    p.2.2.2.ne_zero q.2.2.2.ne_zero p.2.2.1 (q.2.2.1.trans (by omega))
  · intro i
    exact (scaled_root_iff hk hkn _).mp (reflectedSite_root (by omega) hr (i := i.val+1)
      (by omega) (by omega))
  · intro i
    apply eval_gap_of_scaled hk (by omega)
    have h₁ := reflectedSite_sign (by omega : 2 ≤ k) hs hc (i := i.val) (by omega)
    have h₂ := reflectedSite_sign (by omega : 2 ≤ k) hs hc (i := i.val+1) (by omega)
    have h := mul_pos h₁ h₂
    rw [mul_mul_mul_comm,←pow_add,show n+i.val+(n+(i.val+1)) = 1+2*(n+i.val) by omega,
      add_even_sign,pow_one,neg_one_mul] at h
    exact neg_pos.mp h

theorem scaledValue_continuous (n k : ℕ) : Continuous (scaledValue n k) := by
  unfold scaledValue
  apply Continuous.div
  · apply (realE n k).differentiable.continuous.comp
    fun_prop
  · fun_prop
  · intro s
    exact pow_ne_zero _ (ne_of_gt (by linarith [Real.exp_pos (-s)]))

/-- The bracket conditions suffice at arbitrary cutoffs. The bounding
intervals may share an endpoint. No uniqueness assumption is required. -/
theorem interlacing_of_positive_brackets {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (l u : ℕ → ℝ)
    (width : ∀ j, j+1 < n/2 → 0 ≤ l j ∧ l j < u j)
    (ordered : ∀ j, j+2 < n/2 → u (j+1) ≤ l j)
    (cross : ∀ j, j+1 < n/2 → scaledValue n k (l j) * scaledValue n k (u j) < 0)
    (upper : ∀ j, j+1 < n/2 → ∀ x ∈ Set.Ioo (l j) (u j), scaledValue n k x = 0 →
      0 < (-1:ℝ)^(j+2) * scaledValue (n+1) k x)
    (center : Odd n → 0 < (-1:ℝ)^(n/2+1) * scaledValue (n+1) k 0) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  have exists_root (j : ℕ) (hj : j+1 < n/2) :
      ∃ x ∈ Set.Ioo (l j) (u j), scaledValue n k x = 0 := by
    have h := (width j hj).2.le
    have cont := (scaledValue_continuous n k).continuousOn (s := Set.Icc (l j) (u j))
    rcases mul_neg_iff.mp (cross j hj) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact intermediate_value_Ioo' h cont ⟨hb,ha⟩
    · exact intermediate_value_Ioo h cont ⟨ha,hb⟩
  let r := fun j => if h : j+1 < n/2 then (exists_root j h).choose else 0
  have spec (j : ℕ) (hj : j+1 < n/2) :
      r j ∈ Set.Ioo (l j) (u j) ∧ scaledValue n k (r j) = 0 := by
    simpa only [r,dif_pos hj] using (exists_root j hj).choose_spec
  have high := (scaled_eventually_negative (n := n+1) hk (by omega)).and (eventually_gt_atTop (max 0 (u 0)))
  obtain ⟨S,hS,hS'⟩ := high.exists
  let s : ℕ → ℝ := fun j => if j = 0 then S else r (j-1)
  apply interlacing_of_positive_sites hk hkn s
  · intro j hj
    cases j with
    | zero => exact (le_max_left _ _).trans_lt hS'
    | succ j => exact (width j hj).1.trans_lt (spec j hj).1.1
  · intro j hj
    cases j with
    | zero => exact (spec 0 hj).1.2.trans ((le_max_right _ _).trans_lt hS')
    | succ j => exact ((spec (j+1) hj).1.2.trans_le (ordered j hj)).trans (spec j (by omega)).1.1
  · intro j hj h
    cases j with
    | zero => omega
    | succ j => exact (spec j h).2
  · intro j hj
    cases j with
    | zero => simpa [s] using hS
    | succ j => exact upper j hj _ (spec j hj).1 (spec j hj).2
  · exact center

end LongCycle
