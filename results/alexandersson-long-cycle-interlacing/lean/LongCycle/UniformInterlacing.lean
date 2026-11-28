import LongCycle.CubicInterlacing
import LongCycle.LargeRatioMiddle
import LongCycle.LargeContour
import LongCycle.HighRatioOuter
import LongCycle.ManyCycleInterlacing
import LongCycle.TwoCycleInterlacing
import LongCycle.SingleRoots

noncomputable section
namespace LongCycle
open Filter Series

/-- A half-unit comparison simultaneous over all angular coordinates. -/
theorem large_ratio_all_coordinates {n k : ℕ} (hk : 11≤k) (hl : 64*k≤n) :
    ∀ s ∈ Set.Icc 0 (3*Real.sqrt n), HalfAngularErrors n (k-1) s := by
  intro s hs
  have back : k-1+1=k := by omega
  have kr : ((k-1:ℕ):ℝ)+1=(k:ℝ) := by exact_mod_cast back
  by_cases high : 2*(k:ℝ)≤s
  · exact halfAngularErrors_large_coordinate (by omega) (by omega) (by rwa [back]) hs.2
  · exact large_ratio_middle_half (by omega) (by rwa [back]) hs.1 hs.2 (by linarith)

/-- Full interlacing beyond an explicit absolute degree in the regime
n≥64k. The proof uses the raw or the occupancy-weighted centers. -/
theorem effective_large_ratio {n k : ℕ} (hk : 3≤k) (hl : 64*k≤n)
    (hn : (4*100000000)^2≤n) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  by_cases sm : k≤10
  · exact cubic_interlacing hk (by rw [max_eq_right (show k≤50 by omega)]; omega)
  let J := endpointIndex n 3
  have cover : ∃ z : ℕ→ℝ, CenterBrackets n k J z := by
    by_cases light : (k:ℝ)≤Real.sqrt n/4
    · exact ⟨powerCenter n,effective_raw_outer_range (by omega) (by omega) (by omega) light (by norm_num)⟩
    · have sz : ((4*100000000:ℝ))^2≤n := by exact_mod_cast hn
      have rr := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr sz
      have kk : 100000000≤k := by exact_mod_cast (show (100000000:ℝ)≤k by linarith)
      exact ⟨occupancyCenter n k,high_ratio_outer kk hl (by linarith)
        (fun u up cu => effective_conditional_occupancy (by omega) k u (by omega) (by omega) up cu)⟩
  obtain ⟨z,br⟩ := cover
  exact row_of_principal_bounds hk (by omega) (by omega) (by norm_num : (12/5:ℝ)≤3) le_rfl z br
    (endpoint_phase_all_cutoffs (by omega) (by omega) (by norm_num)) (large_ratio_all_coordinates (by omega) hl)

/-- A single degree threshold suffices for every cutoff in the large-ratio
range. Both choices of outer centers use exactly c=3. -/
theorem eventually_large_ratio :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 3≤k → 64*k≤n →
      StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  filter_upwards [eventually_ge_atTop ((4*100000000)^2)] with n hn
  exact fun _ hk hl => effective_large_ratio hk hl hn

/-- Explicit bound beyond which all admissible pairs have strict root chains,
independently of both the cutoff and the root coordinates. -/
theorem all_cutoffs_above {n k : ℕ} (hn : 64*10^32≤n) (hk : 3≤k) (kn : k≤n) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  by_cases high : 64*k≤n
  · exact effective_large_ratio hk high (by omega)
  by_cases single : n+1<2*k
  · exact single_cycle_interlacing hk kn single
  by_cases first : n=2*k-1
  · subst n
    have eq : 2*k-1+1=2*k := by omega
    rw [eq]
    exact first_transition_large (by omega)
  exact many_cycle_interlacing (by omega) (by omega) (by omega)

theorem uniform_degree_threshold :
    ∃ N : ℕ, ∀ n≥N, ∀ k : ℕ, 3≤k → k≤n →
      StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) :=
  ⟨64*10^32,fun _ hn _ hk kn => all_cutoffs_above hn hk kn⟩

/-- The set of exceptions to the strict, degree-exhausting interlacing
statement for the permutation polynomials is finite. -/
theorem finite_exception_set :
    Set.Finite {p : ℕ×ℕ | 3≤p.2 ∧ p.2≤p.1 ∧
      ¬ StrictNegativePair (normalizedE p.1 p.2) (normalizedE (p.1+1) p.2) (p.1-2)} := by
  obtain ⟨N,hN⟩ := uniform_degree_threshold
  apply ((Finset.range N).product (Finset.range N)).finite_toSet.subset
  rintro ⟨n,k⟩ ⟨hk,hkn,no⟩
  have small : n<N := by by_contra! hn; exact no (hN n hn k hk hkn)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr small,Finset.mem_range.mpr (by omega)⟩

end LongCycle
