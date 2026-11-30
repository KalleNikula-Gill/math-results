import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CyclotomicWitness

def p : Nat := 100049
def q : Nat := 600293
def r : Nat := 14765469082437817948008665296969873174830593817444353
def K : Nat := 443391635925107185015575358661961907110923413231212825050711362
def b : Nat := 3
def f : Nat := 2^128
def k : Nat := 43391813734117
def t : Nat := 60058364186
def qi : Nat := 100048

def smallPrime (n : Nat) : Bool := Id.run do
  if n < 2 then return false
  for d in [2:n] do
    if d*d > n then break
    if n % d == 0 then return false
  return true

-- Squaring ladder with fuel greater than the number of exponent bits.
def modularPow (base e modn fuel : Nat) : Nat := Id.run do
  let mut a := base % modn
  let mut s := 1
  let mut n := e
  for _ in [:fuel] do
    if n == 0 then break
    if n % 2 == 1 then s := s*a % modn
    a := a*a % modn
    n := n/2
  return s

def indicator (x : Int) : Int :=
  if x ≥ 0 ∧ (x*qi % p)*q ≤ x then 1 else 0

def cutCoeff (i : Int) : Int :=
  if i ≤ (K/r : Nat) then indicator i - indicator (i-1) else 0

def coefficient : Int :=
  ((List.range p).map fun (i : Nat) =>
    let j := ((t : Int)*(K-(i : Int)) % (p*q : Nat))
    let j' := ((t : Int)*(K-(i : Int)-q) % (p*q : Nat))
    cutCoeff j - cutCoeff j').sum

theorem exampleCertificate :
    smallPrime p = true ∧ smallPrime q = true ∧ r > q ∧ r = k*f+1 ∧ k % 2 = 1 ∧ r < f*f ∧
    modularPow b (r-1) r 512 = 1 ∧ Nat.gcd (modularPow b ((r-1)/2) r 512 - 1) r = 1 ∧
    r*t % (p*q) = 1 ∧ q*qi % p = 1 ∧ coefficient = 7 := by native_decide

#print axioms exampleCertificate
end CyclotomicWitness
