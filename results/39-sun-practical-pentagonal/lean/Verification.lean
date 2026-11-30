import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SunPentagonal

theorem pentagonal_square_identity (x : Int) :
    (6*x-1)^2 = 12*x*(3*x-1)+1 := by grind

/-- If z is an odd square root modulo 8m, one of z and z+4m
is a square root modulo 16m. The congruences are stated with witnesses. -/
theorem lifts_at_next_scale (A m z k u : Int)
    (hz : z = 2*u+1) (h : z^2 = A+8*m*k) :
    (∃ t : Int, z^2 = A+16*m*t) ∨
    (∃ t : Int, (z+4*m)^2 = A+16*m*t) := by
  by_cases he : k % 2 = 0
  · left
    refine ⟨k/2, ?_⟩
    have hk : k = 2*(k/2) := by omega
    grind
  · right
    refine ⟨(k+z+2*m)/2, ?_⟩
    have hk : k+z+2*m = 2*((k+z+2*m)/2) := by omega
    grind

#print axioms pentagonal_square_identity
#print axioms lifts_at_next_scale
end SunPentagonal
