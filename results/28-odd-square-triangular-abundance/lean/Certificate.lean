import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace AbundantSquareTriangular

def factors : List (Nat × Nat) :=
  [(5,3),(7,2),(13,2),(23,1),(29,1),(31,2),(41,1),(53,1),(71,1),
   (109,1),(127,1),(149,1),(151,1),(197,1),(199,1),(239,1),(269,1),
   (271,1),(349,1),(353,1),(461,1),(463,1),(631,1),(751,1),(991,1)]

def step (m : Nat) (s : Nat × Nat) : Nat × Nat :=
  ((6*s.1 + m - s.2) % m,s.1)

def residue (m n : Nat) : Nat :=
  ((List.range n).foldl (fun s _ => step m s) (1,0)).2

def smallPrime (p : Nat) : Bool :=
  p ≥ 2 && (List.range p).all (fun v => v < 2 || p % v != 0)

def D : Nat := ((factors.map fun (p,e) => p^(2*e))).foldl (· * ·) 1
def sigmaD : Nat := (factors.map fun (p,e) => ((List.range (2*e+1)).map (p^·)).sum).foldl (· * ·) 1

theorem factorCertificate :
  (factors.map Prod.fst).eraseDups.length = 25 ∧
  factors.all (fun (p,e) => smallPrime p && residue (p^e) 51975 == 0) = true ∧
  51975 % 2 = 1 ∧ 2*D < sigmaD := by native_decide

#print axioms factorCertificate

def exactPair : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => let s := exactPair n; (6*s.1-s.2,s.1)

def U (n : Nat) : Int := (exactPair n).2

def reducedStep (m : Int) (s : Int × Int) : Int × Int := ((6*s.1-s.2) % m,s.1)

def reducedPair (m : Int) (n : Nat) : Int × Int :=
  (List.range n).foldl (fun s _ => reducedStep m s) (1 % m,0)

theorem reduced_succ (m : Int) (n : Nat) : reducedPair m (n+1) = reducedStep m (reducedPair m n) := by
  simp [reducedPair,List.range_succ]

theorem reduction (m : Int) (n : Nat) :
    reducedPair m n = ((exactPair n).1 % m,(exactPair n).2 % m) := by
  induction n with
  | zero => simp [reducedPair,exactPair]
  | succ n ih =>
      simp only [reduced_succ,ih,reducedStep,exactPair]
      congr 1
      rw [Int.sub_emod (6 * ((exactPair n).1 % m)) ((exactPair n).2 % m) m]
      have hm : (6*((exactPair n).1 % m)) % m = (6*(exactPair n).1) % m := by
        rw [Int.mul_emod 6 ((exactPair n).1 % m) m,Int.emod_emod]
        rw [Int.mul_emod 6 (exactPair n).1 m]
      rw [hm,Int.emod_emod, ← Int.sub_emod]

theorem integerResidueCertificate :
    factors.all (fun (p,e) => (reducedPair ((p^e : Nat) : Int) 51975).2 == 0) = true := by
  native_decide

theorem displayedDivisors {p e : Nat} (h : (p,e) ∈ factors) : ((p^e : Nat) : Int) ∣ U 51975 := by
  have hs := beq_iff_eq.mp (List.all_eq_true.mp integerResidueCertificate (p,e) h)
  rw [reduction] at hs
  exact Int.dvd_iff_emod_eq_zero.mpr hs

def pellPair : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => let s := pellPair n; (3*s.1+8*s.2,s.1+3*s.2)

theorem pellIdentity (n : Nat) : (pellPair n).1^2 - 8*(pellPair n).2^2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [pellPair]
    grind

theorem recurrenceIdentity (n : Nat) : exactPair n = ((pellPair (n+1)).2,(pellPair n).2) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [exactPair,ih,pellPair]; congr 1 <;> omega

theorem pellParity (n : Nat) : (pellPair n).1 % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pellPair]; omega

theorem pellNonnegative (n : Nat) : 1 ≤ (pellPair n).1 ∧ 0 ≤ (pellPair n).2 := by
  induction n with
  | zero => decide
  | succ k ih => simp only [pellPair]; omega

theorem indexIsSquareTriangular (n : Nat) :
    ∃ j : Int, 0 ≤ j ∧ j*(j+1) = 2*(U n)^2 := by
  let v := (pellPair n).1
  let j := (v-1)/2
  have hp := pellParity n
  change v % 2 = 1 at hp
  have h : v = 2*j+1 := by dsimp [j]; omega
  have hq := pellIdentity n
  change v^2 - 8*(pellPair n).2^2 = 1 at hq
  have hf := congrArg (fun x : Int × Int => x.2) (recurrenceIdentity n)
  have he : U n = (pellPair n).2 := hf
  have hpos : 1 ≤ v := (pellNonnegative n).1
  refine ⟨j, by omega, ?_⟩
  rw [he]
  rw [h] at hq
  grind

#print axioms displayedDivisors
#print axioms indexIsSquareTriangular

end AbundantSquareTriangular
