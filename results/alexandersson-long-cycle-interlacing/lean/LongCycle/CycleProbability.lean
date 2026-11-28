import LongCycle.SingleRoots

noncomputable section
namespace LongCycle
open Polynomial

/-- The unweighted probability in the cycle-length estimates. -/
def cycleProbability (k n : ℕ) : ℝ := (realE n k).eval 1 / (n.factorial:ℝ)

theorem single_mass (n : ℕ) (hn : 3 ≤ n) : (realE n n).eval 1 = ((n-1).factorial:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [realE,three_cycle,integerPoly_map,natPoly]
  | succ n hn ih =>
    rw [real_single_rec n (by omega),ih]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]

theorem single_probability {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) (hlt : n<2*k) :
    cycleProbability k n = 1/(n:ℝ) := by
  have hE : realE n k = realE n n := by rw [realE,single_eq_E hn hlt]; rfl
  rw [cycleProbability,hE,single_mass n (by omega)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [Nat.factorial_succ,field]

theorem probability_recurrence (k n : ℕ) (hk : 3 ≤ k) (hn : k ≤ n+1) :
    ((n:ℝ)+1)*cycleProbability k (n+1) =
      (n:ℝ)*cycleProbability k n + cycleProbability k (n+1-k) := by
  have bin : (n.choose (k-1):ℝ)*((k-1).factorial:ℝ)*((n+1-k).factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast (show n.choose (k-1)*(k-1).factorial*(n+1-k).factorial = n.factorial by
      rw [show n+1-k = n-(k-1) by omega]; exact Nat.choose_mul_factorial_mul_factorial (by omega))
  have hE : (realE (n+1) k).eval 1 = (n:ℝ)*(realE n k).eval 1 +
      (n.choose (k-1):ℝ)*((k-1).factorial:ℝ)*(realE (n+1-k) k).eval 1 := by
    have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval 1)
      (insertion_recurrence n k (by omega))
    simpa [realE,←single_mass k hk] using h
  simp only [cycleProbability,hE,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  have hf' : ((n+1-k).factorial:ℝ) ≠ 0 := by positivity
  have hpos : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hf,hf',hpos]
  linear_combination (realE (n+1-k) k).eval 1 * bin

/-- The two uniform probability bounds used when conditioning on long color cycles. -/
theorem probability_bounds {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    1/(2*(k:ℝ)-1) ≤ cycleProbability k n ∧ cycleProbability k n ≤ 1/(k:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n<2*k
    · rw [single_probability hk hn hs]
      have kp : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
      have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
      have top : (n:ℝ) ≤ 2*k-1 := by
        have h : (n:ℝ)+1 ≤ 2*k := by exact_mod_cast (show n+1 ≤ 2*k by omega)
        linarith
      exact ⟨one_div_le_one_div_of_le np top,one_div_le_one_div_of_le kp (by exact_mod_cast hn)⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h₀ := ih m (by omega) (by omega)
    have h₁ := ih (m+1-k) (by omega) (by omega)
    have h := probability_recurrence k m hk hn
    have mp : (0:ℝ) ≤ m := Nat.cast_nonneg _
    have mp' : (0:ℝ) < (m:ℝ)+1 := by positivity
    constructor
    · apply le_of_mul_le_mul_left _ mp'
      rw [h]
      nlinarith only [mul_le_mul_of_nonneg_left h₀.1 mp,h₁.1]
    · apply le_of_mul_le_mul_left _ mp'
      rw [h]
      nlinarith only [mul_le_mul_of_nonneg_left h₀.2 mp,h₁.2]

end LongCycle
