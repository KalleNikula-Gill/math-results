import Std

namespace CubeSum

/-- Cubic correction from a sum-preserving symmetric perturbation. -/
theorem pair_correction (a d : Int) :
    (a+d)+(a-d) = 2*a ∧ (a+d)^3+(a-d)^3 = 2*a^3+6*a*d^2 := by
  constructor <;> grind

/-- Let the tuple consist of one entry b*a and m copies of a. -/
theorem exactFamilyEquation (a b m : Int) (hm : m = 2*b^3-3*b)
    (ha : 3*a = 4*b*(b^2-1)) :
    (b*a + m*a)^2 = (b*a)^3 + m*a^3 := by
  grind

/-- Divisibility via the product of three consecutive integers. -/
theorem factor_three (b : Int) : (b*(b^2-1)) % 3 = 0 := by
  have hf : b*(b^2-1) = (b-1)*b*(b+1) := by grind
  rw [hf, Int.mul_emod, Int.mul_emod (b-1) b]
  have h1 : (b-1)%3 = ((b%3)-1)%3 := by
    rw [Int.sub_emod]
    rfl
  have h2 : (b+1)%3 = ((b%3)+1)%3 := by
    rw [Int.add_emod]
    rfl
  rw [h1,h2]
  have hm : b%3=0 ∨ b%3=1 ∨ b%3=2 := by omega
  rcases hm with h|h|h <;> rw [h] <;> decide

#print axioms pair_correction
#print axioms exactFamilyEquation
#print axioms factor_three
end CubeSum
