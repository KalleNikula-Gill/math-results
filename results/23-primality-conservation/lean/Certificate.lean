import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Conservation

def chains : List (Nat × List Nat) :=
  [(1, [13, 37, 109, 433, 1693, 6733, 26893, 107509, 430009, 1719901, 6879589, 27518341, 110073169, 440292613, 1761170413, 7044681649, 28178726353]),
   (5, [5, 17, 53, 197, 773, 3089, 12329, 49277, 197033, 788129, 3152489, 12609953, 50439773, 201759029, 807036101, 3228144377, 12912577481]),
   (7, [7, 19, 67, 223, 883, 3511, 14011, 55987, 223939, 895651, 3582559, 14330227, 57320827, 229283227, 917132803, 3668531131, 14674124431]),
   (11, [11, 23, 83, 311, 1223, 4871, 19463, 77783, 311123, 1244483, 4977767, 19910999, 79643843, 318575339, 1274301299, 5097205067, 20388820247])]

-- Trial division by every integer up to sqrt(n); deterministic checker.
def trialPrime (n : Nat) : Bool := Id.run do
  if n < 2 then return false
  for d in [2:n] do
    if d*d > n then break
    if n % d == 0 then return false
  return true

def upper (q : Nat) := q + 12*(q/4)

def goodChain (item : Nat × List Nat) : Bool :=
  let (a, vals) := item
  vals.head! == (if a == 1 then 13 else a) &&
  vals.getLast! ≥ 8000000000 &&
  vals.all (fun p => trialPrime p && p % 12 == a) &&
  (vals.zip vals.tail).all (fun (x,y) => x < y && y ≤ upper x)

theorem allFourChains : chains.all goodChain = true := by native_decide

theorem squareFourthPowerConstruction {q j : Nat} (h : 4*j ≤ q) :
    4*j+(q-4*j) = q ∧ 16*j+(q-4*j) = q+12*j := by omega

#print axioms allFourChains
#print axioms squareFourthPowerConstruction
end Conservation
