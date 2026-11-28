import LongCycle.FiniteTheorem
import LongCycle.Through256
import LongCycle.Reflection
import LongCycle.Phase
import LongCycle.DividedDifference
import LongCycle.AnalyticKernel
import LongCycle.CycleProbability
import LongCycle.OccupancyRatio
import LongCycle.SignCriterion
import LongCycle.Kernel16Rows
import LongCycle.CycleVariation
import LongCycle.FixedPhase

import LongCycle.UniformInterlacing
import LongCycle.SmallCutoffInterlacing
import LongCycle.TwoCycleInterlacing
import LongCycle.FixedCutoffInterlacing
import LongCycle.ManyCycleInterlacing
import LongCycle.StripResult
import LongCycle.WeightedCenter
import LongCycle.GammaCone
import LongCycle.FirstOuter

namespace LongCycle

/-- The original model, common zero, and complete strictly interlacing
negative root lists in the two ranges proved here. -/
theorem verified_range {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (range : n+1 ≤ 256 ∨ n+1 < 2*k) :
    realE n k = Polynomial.X * normalizedE n k ∧
    realE (n+1) k = Polynomial.X * normalizedE (n+1) k ∧
    (normalizedE n k).coeff 0 = 1 ∧ (normalizedE (n+1) k).coeff 0 = 1 ∧
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  have s := shape_all_sizes n k hk hkn
  have t := shape_all_sizes (n+1) k hk (by omega)
  refine ⟨s.1,t.1,s.2.1,t.2.1,?_⟩
  exact range.elim (interlacing_through_256 hk hkn) (single_cycle_interlacing hk hkn)

/-- All first two-cycle transitions. The bounded part is supplied by the
same exact certificate as the other pairs through upper size 256. -/
theorem first_two_cycle_interlacing {k : ℕ} (hk : 3 ≤ k) :
    StrictNegativePair (normalizedE (2*k-1) k) (normalizedE (2*k) k) (2*k-1-2) := by
  by_cases small : k≤128
  · have next : 2*k-1+1=2*k := by omega
    simpa only [next] using interlacing_through_256 (n:=2*k-1) hk (by omega) (by omega)
  · exact first_transition_large (by omega)


/-- Complete strictly alternating root lists for all upper sizes through
288, all pairs through the first three-cycle row and the large-cutoff sector. -/
theorem verified_regimes {n k : ℕ} (hk : 3≤k) (hkn : k≤n)
    (range : n+1≤288 ∨ n+1≤3*k ∨ (10^32≤k ∧ n≤64*k)) :
    realE n k = Polynomial.X * normalizedE n k ∧
    realE (n+1) k = Polynomial.X * normalizedE (n+1) k ∧
    (normalizedE n k).coeff 0 = 1 ∧ (normalizedE (n+1) k).coeff 0 = 1 ∧
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  have p := shape_all_sizes n k hk hkn
  have q := shape_all_sizes (n+1) k hk (by omega)
  refine ⟨p.1,q.1,p.2.1,q.2.1,?_⟩
  by_cases finite : n+1≤288
  · exact interlacing_through_288 hk hkn finite
  by_cases single : n+1<2*k
  · exact single_cycle_interlacing hk hkn single
  by_cases first : n=2*k-1
  · subst n
    have next : 2*k-1+1=2*k := by omega
    rw [next]
    exact first_transition_large (by omega)
  rcases range with bounded | three | many
  · exact False.elim (finite bounded)
  · exact two_cycle_interlacing_large (by omega) (by omega) (by omega)
  · exact many_cycle_interlacing many.1 (by omega) many.2

/-- The exact four simple-zero conclusions and the full strict root chain
hold eventually for every fixed admissible minimum cycle length. -/
theorem eventual_verified_chain (k : ℕ) (hk : 3≤k) :
    ∃ N : ℕ, ∀ n ≥ N, realE n k = Polynomial.X * normalizedE n k ∧
      realE (n+1) k = Polynomial.X * normalizedE (n+1) k ∧
      (normalizedE n k).coeff 0 = 1 ∧ (normalizedE (n+1) k).coeff 0 = 1 ∧
      StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  obtain ⟨N,roots⟩ := fixed_cutoff_degree_threshold k hk
  refine ⟨max N k,fun n hn => ?_⟩
  have a := shape_all_sizes n k hk ((le_max_right _ _).trans hn)
  have b := shape_all_sizes (n+1) k hk (by omega)
  exact ⟨a.1,b.1,a.2.1,b.2.1,roots n ((le_max_left _ _).trans hn)⟩

/-- Strict, degree-exhausting interlacing together with the exact simple
factor X in both of the original permutation polynomials, in every range
covered by the finite computation or the uniform analytic comparisons. -/
theorem verified_parameter_region {n k : ℕ} (hk : 3≤k) (kn : k≤n)
    (range : n+1≤288 ∨ n+1≤3*k ∨ k≤10 ∨ 10^32≤k ∨
      64*(max k 50)^3≤n ∨ (64*k≤n ∧ (4*100000000)^2≤n)) :
    realE n k = Polynomial.X * normalizedE n k ∧
    realE (n+1) k = Polynomial.X * normalizedE (n+1) k ∧
    (normalizedE n k).coeff 0 = 1 ∧ (normalizedE (n+1) k).coeff 0 = 1 ∧
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  by_cases finite : n+1≤288
  · exact verified_regimes hk kn (Or.inl finite)
  by_cases three : n+1≤3*k
  · exact verified_regimes hk kn (Or.inr (Or.inl three))
  have p := shape_all_sizes n k hk kn
  have q := shape_all_sizes (n+1) k hk (by omega)
  refine ⟨p.1,q.1,p.2.1,q.2.1,?_⟩
  rcases range with bound | low | small | huge | cubic | high
  · exact False.elim (finite bound)
  · exact False.elim (three low)
  · exact small_cutoff_interlacing (by omega) hk small
  · by_cases h : n≤64*k
    · exact many_cycle_interlacing huge (by omega) h
    · exact effective_large_ratio hk (by omega) (by omega)
  · exact cubic_interlacing hk cubic
  · exact effective_large_ratio hk high.1 high.2

end LongCycle

