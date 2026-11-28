import LongCycle.Geometry
import LongCycle.SingleRoots

namespace LongCycle

theorem interlacing_of_certificate {data : ByteArray} {N n k : ℕ}
    (checks : Finite.certificate data N = true) (hk : 3 ≤ k) (hkn : k ≤ n) (hN : n+1 ≤ N) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  by_cases hsmall : n+1 < 2*k
  · exact single_cycle_interlacing hk hkn hsmall
  simp only [Finite.certificate, Bool.and_eq_true] at checks
  have t := Finite.every_spec.mp checks.2 k (by omega)
  simp only [if_neg (by omega : ¬ k < 3)] at t
  exact Finite.certified_pair hk (by omega) (by omega) checks.1 t

end LongCycle
