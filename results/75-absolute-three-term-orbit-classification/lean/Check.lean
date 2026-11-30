import Std

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000


def step (a b c : Int) : Int × Int × Int :=
  (b,c, if c-b-a ≥ 0 then c-b-a else -(c-b-a))

theorem flatPeriod (a b : Int) (ha : a ≥ 0) (hb : b ≥ 0) :
    step a b a = (b,a,b) ∧ step b a b = (a,b,a) := by
  have he : a-b-a = -b := by omega
  have he' : b-a-b = -a := by omega
  simp only [step, he, he']
  constructor <;> congr 2 <;> split <;> omega

theorem twoStep (a b d : Int) (ha : a ≥ 0) (hd : d > 0) (hb : b ≥ d) :
    (let (x,y,z) := step a b (a+d); step x y z) = (a+d,b-d,a+2*d) := by
  have h1 : step a b (a+d) = (b,a+d,b-d) := by
    unfold step
    congr 2
    split <;> omega
  rw [h1]
  change step b (a+d) (b-d) = (a+d,b-d,a+2*d)
  unfold step
  congr 2
  split <;> omega

theorem reducedStep (a r d : Int) (hrd : r < d) :
    step a r (a+d) = (r,a+d,d-r) := by
  unfold step
  have h : 0 ≤ a+d-r-a := by omega
  rw [if_pos h]
  congr 2 <;> omega

theorem strictReduction (r d : Int) (hr : 0 < r) (hrd : r < d) :
    -(d-2*r) < d ∧ d-2*r < d := by omega

theorem normalizedOuterParity (a b c : Int) :
    let (_,_,v) := step a b c
    (v-b)%2 = (c-a)%2 := by
  simp only [step]
  split <;> omega

#print axioms flatPeriod
#print axioms twoStep
#print axioms reducedStep
#print axioms strictReduction
#print axioms normalizedOuterParity
