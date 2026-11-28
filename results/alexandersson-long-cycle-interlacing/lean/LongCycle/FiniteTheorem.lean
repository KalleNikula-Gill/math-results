import LongCycle.Verified256
import LongCycle.CertificateSound

namespace LongCycle

/-- All admissible pairs whose upper permutation size is at most 256. -/
theorem interlacing_through_256 {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hN : n+1 ≤ 256) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) :=
  interlacing_of_certificate Finite.validated_geometry_through_256 hk hkn hN

end LongCycle
