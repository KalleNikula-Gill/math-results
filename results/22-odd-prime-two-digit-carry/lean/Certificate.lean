import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PrimeCarry

def limit := 1025000

def sieve (n : Nat) : Array Bool := Id.run do
  let mut a := Array.replicate (n+1) true
  a := a.set! 0 false
  a := a.set! 1 false
  for p in [2:n+1] do
    if p*p > n then break
    if a[p]! then
      let mut j := p*p
      while j ≤ n do
        a := a.set! j false
        j := j+p
  return a

def primeCounts (s : Array Bool) : Array Nat := Id.run do
  let mut a := Array.replicate s.size 0
  let mut k := 0
  for i in [:s.size] do
    if s[i]! then k := k+1
    a := a.set! i k
  return a

def digitSum (n p : Nat) := n % p + n / p % p

def finiteCheck : Bool := Id.run do
  let s := sieve limit
  let ps := (List.range 132).filter fun p => p % 2 == 1 && s[p]!
  for n in [79:1795600] do
    if !(ps.any (fun p => digitSum n p ≥ p)) then return false
  let c := primeCounts s
  for t in [1340:1000001] do
    let b := t+t/40
    if c[b]! - c[t+1]! ≤ 1+(b-t)^2/b then return false
  return true

theorem finiteCertificates : finiteCheck = true := by native_decide

theorem thresholdFails (p : Nat) (hp : p ≤ 78) :
    (p % 2 = 1 ∧ (sieve 78)[p]! = true) → digitSum 78 p < p := by
  have hf : ((List.range 79).all fun p =>
      !(p % 2 == 1 && (sieve 78)[p]!) || decide (digitSum 78 p < p)) = true := by native_decide
  intro ⟨ho,hpr⟩
  simpa [ho,hpr] using (List.all_eq_true.mp hf p (List.mem_range.mpr (by omega)))

#print axioms finiteCertificates
#print axioms thresholdFails
end PrimeCarry
