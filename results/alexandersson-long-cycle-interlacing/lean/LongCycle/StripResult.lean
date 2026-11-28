import LongCycle.StripBatch003
import LongCycle.StripBatch015
import LongCycle.StripBatch027
import LongCycle.StripBatch039
import LongCycle.StripBatch051
import LongCycle.StripBatch063
import LongCycle.StripBatch075
import LongCycle.StripBatch087
import LongCycle.StripBatch099
import LongCycle.StripBatch111
import LongCycle.StripBatch123
import LongCycle.StripBatch135
import LongCycle.FiniteTheorem

namespace LongCycle.Finite.ExtendedStrip

/-- The checker validates row recurrence coefficients, endpoint signs, and the
ordering of the full pairs of isolating brackets for the new strip. -/
theorem all_checked : every 142 (fun i => stripValid (i+3)) = true := by
  apply every_spec.mpr
  intro i hi
  by_cases hi3 : i < 12
  · have h := every_spec.mp batch003 i (by omega)
    exact h
  by_cases hi15 : i < 24
  · have h := every_spec.mp batch015 (i-12) (by omega)
    rwa [show i-12+15=i+3 by omega] at h
  by_cases hi27 : i < 36
  · have h := every_spec.mp batch027 (i-24) (by omega)
    rwa [show i-24+27=i+3 by omega] at h
  by_cases hi39 : i < 48
  · have h := every_spec.mp batch039 (i-36) (by omega)
    rwa [show i-36+39=i+3 by omega] at h
  by_cases hi51 : i < 60
  · have h := every_spec.mp batch051 (i-48) (by omega)
    rwa [show i-48+51=i+3 by omega] at h
  by_cases hi63 : i < 72
  · have h := every_spec.mp batch063 (i-60) (by omega)
    rwa [show i-60+63=i+3 by omega] at h
  by_cases hi75 : i < 84
  · have h := every_spec.mp batch075 (i-72) (by omega)
    rwa [show i-72+75=i+3 by omega] at h
  by_cases hi87 : i < 96
  · have h := every_spec.mp batch087 (i-84) (by omega)
    rwa [show i-84+87=i+3 by omega] at h
  by_cases hi99 : i < 108
  · have h := every_spec.mp batch099 (i-96) (by omega)
    rwa [show i-96+99=i+3 by omega] at h
  by_cases hi111 : i < 120
  · have h := every_spec.mp batch111 (i-108) (by omega)
    rwa [show i-108+111=i+3 by omega] at h
  by_cases hi123 : i < 132
  · have h := every_spec.mp batch123 (i-120) (by omega)
    rwa [show i-120+123=i+3 by omega] at h
  have h := every_spec.mp batch135 (i-132) (by omega)
  rwa [show i-132+135=i+3 by omega] at h


end LongCycle.Finite.ExtendedStrip

namespace LongCycle

theorem interlacing_through_288 {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hN : n+1 ≤ 288) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  by_cases prior : n+1 ≤ 256
  · exact interlacing_through_256 hk hkn prior
  by_cases single : n+1 < 2*k
  · exact single_cycle_interlacing hk hkn single
  have entry := Finite.every_spec.mp Finite.ExtendedStrip.all_checked (k-3) (by omega)
  rw [show k-3+3=k by omega] at entry
  exact Finite.ExtendedStrip.pair_of_stripValid entry hk (by omega) (by omega) (by omega)

end LongCycle

#print axioms LongCycle.interlacing_through_288

