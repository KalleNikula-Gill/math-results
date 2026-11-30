import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Pisot
abbrev Matrix := Array (Array Int)

def initial : Array Int := #[31,101,331,1081,3531]
def coefficients : Array Int := #[1,2,3,3,2]
def degree := initial.size

def w (n : Nat) : Array Int := Id.run do
  let mut a := initial
  for i in [0:n] do
    let mut s := 0
    for j in [0:degree] do
      s := s + a[i+j]! * coefficients[j]!
    a := a.push s
  return a

def indices : List Nat := List.range degree

def A (i j : Nat) : Int :=
  if i+1 = degree then coefficients[j]! else if i+1 = j then 1 else 0

def pairs : Array (Nat × Nat) :=
  (indices.flatMap fun i => (indices.filter (fun j => i<j)).map (i,·)).toArray

def make (n : Nat) (f : Nat → Nat → Int) : Matrix :=
  (List.range n).toArray.map fun i => (List.range n).toArray.map (f i)

def dim := pairs.size

def secondMinors : Matrix := make dim fun i j =>
  let (a,b) := pairs[i]!
  let (c,d) := pairs[j]!
  A a c * A b d - A a d * A b c

def identity := make dim fun i j => if i=j then 1 else 0

def mmul (X Y : Matrix) : Matrix := make dim fun i j =>
  ((List.range dim).map fun k => X[i]![k]! * Y[k]![j]!).sum

def pow (M : Matrix) : Nat → Matrix
  | 0 => identity
  | n+1 => mmul (pow M n) M

def recurrence : List Int := [-1,6,-14,22,-40,80,-112,54,18,8]
def rhs (M : Matrix) : Matrix := make dim fun i j =>
  (recurrence.zipIdx.map fun (c,k) => c * (pow M k)[i]![j]!).sum

theorem minorIdentity : pow secondMinors 12 = rhs secondMinors := by native_decide

def gap (ws : Array Int) (n : Nat) : Int := ws[n]! * ws[n+2]! - ws[n+1]! ^ 2
def shift (ws : Array Int) (n : Nat) : Int := ws[n+2]! - 2 * ws[n+1]! + ws[n]!
def u (ws : Array Int) (n : Nat) : Int := (ws[n]! - 1)/10
def residual (ws : Array Int) (n : Nat) : Int := u ws n*u ws (n+2) - u ws (n+1)^2
def a := w 1010

def inductionBase : Bool := (List.range 12).all fun i =>
  let n := 8+i
  (gap a n).natAbs ≤ (a[n]!).toNat

theorem inductionData : inductionBase = true := by native_decide

def nonlinear (x y : Int) : Int := y*y/x

theorem firstThousandUpdates :
    (List.range 1000).all (fun n => u a (n+2) == nonlinear (u a n) (u a (n+1))) = true := by
  native_decide

#print axioms minorIdentity
#print axioms inductionData
#print axioms firstThousandUpdates
end Pisot
