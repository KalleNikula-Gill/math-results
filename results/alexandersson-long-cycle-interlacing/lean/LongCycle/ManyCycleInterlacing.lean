import LongCycle.SingletonSector
import LongCycle.CappedOuter
import LongCycle.UnshiftedPhase

noncomputable section
namespace LongCycle
open Series

/-- An unbounded two-parameter family in which up to 64 cycles can occur. -/
theorem many_cycle_interlacing {n k : ℕ} (hk : 10^32≤k) (hl : 2*k≤n) (hu : n≤64*k) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  let J := endpointIndex n 4
  let z := occupancyCenter n k
  have ge := endpoint_geometry (n:=n) (c:=4) (by omega) (by norm_num)
  obtain ⟨width,order,cross,next⟩ := bounded_cycle_outer_64 (n:=n) (k:=k) (c:=4)
    (by omega) (by omega) hu (by norm_num)
  apply interlacing_from_unshifted_phase (by omega : 3≤k) (by omega) (J:=J) ge.1
    (fun j => z j-2/5) (fun j => z j+2/5) width order cross next
  exact fun s hs => singleton_sector_phase hk hl hu hs.1 (hs.2.trans ge.2.2.2)

end LongCycle
