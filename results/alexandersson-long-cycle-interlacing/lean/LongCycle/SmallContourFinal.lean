import LongCycle.SmallContourConclusion
import LongCycle.SmallContourVerified

noncomputable section
namespace LongCycle.SmallContour

/-- This certificate bounds the actual polynomial of short cycles on the disk
up to 6R/5. The two numerical conclusions give the direct contour remainder
majorant and the possible secondary pole pair in the candidate argument. -/
theorem small_cycle_contour_certificate {k n : ℕ} {s : ℝ}
    (hk : k≤10) (hs : 0≤s) (hu : s≤2*k) (hn : 256≤n) :
    ∃ M : ℝ, 0≤M ∧
      (∀ z : ℂ, ‖z‖≤(6/5:ℝ)*‖pole s 0‖ →
        ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ M) ∧
      11*‖pole s 0‖^2/Real.pi*Real.exp (2*M)*(10/11:ℝ)^n < 33/1000 ∧
      (8*Real.pi^2≤11/25*‖pole s 0‖^2 →
        3*Real.exp (2*M)*(‖pole s 0‖^2/(‖pole s 0‖^2+8*Real.pi^2))^128 < 1/10^8) :=
  conclusion_of_cells data_valid data_covers hk hs hu hn

end LongCycle.SmallContour

#print axioms LongCycle.SmallContour.small_cycle_contour_certificate
