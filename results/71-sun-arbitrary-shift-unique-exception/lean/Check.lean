import Std

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def powModGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel+1, x, n, acc =>
    if n = 0 then acc else
    powModGo m fuel (x*x % m) (n/2) (if n % 2 = 1 then acc*x % m else acc)

def powMod (x n m : Nat) : Nat := powModGo m (n.log2+1) (x%m) n (1%m)

def noDiv (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, d => if n < d*d then true else n%d != 0 && noDiv n fuel (d+1)

def primeCheck (n : Nat) : Bool :=
  decide (2 ≤ n) &&
  noDiv n n 2

def primitive11 (a : Nat) : Bool :=
  a%11 != 0 && (List.range' 1 9).all (fun k => powMod a k 11 != 1)

def adjacent11 (shift a b : Nat) : Bool := primitive11 ((shift + a*b)%11)

def cycleSearch (shift start : Nat) : Nat → Nat → List Nat → Bool
  | 0, cur, xs => xs.isEmpty && adjacent11 shift cur start
  | fuel+1, cur, xs =>
    xs.any (fun b => adjacent11 shift cur b && cycleSearch shift start fuel b (xs.erase b))

theorem exactShiftExceptionsAtEleven :
    ((List.range 11).filter (fun s => !(cycleSearch s 1 9 1 (List.range' 2 9)))) = [2] := by
  native_decide

def neighbors (a : Nat) : List Nat :=
  (List.range' 1 10).filter (fun b => (a != b) && adjacent11 2 a b)

theorem forcedProperCycle : neighbors 2 = [3,8] ∧ neighbors 9 = [3,8] := by native_decide

#print axioms exactShiftExceptionsAtEleven
#print axioms forcedProperCycle

def pathFrom (param cur : Nat) : List Nat → Bool
  | [] => adjacent11 param cur 1
  | x::xs => adjacent11 param cur x && pathFrom param x xs

theorem searchComplete (param : Nat) {xs ys : List Nat} {cur : Nat}
    (h : ys.Perm xs) (e : pathFrom param cur ys = true) :
    cycleSearch param 1 ys.length cur xs = true := by
  induction ys generalizing xs cur with
  | nil =>
      have h0 := h.symm.eq_nil
      subst xs
      simpa [cycleSearch, pathFrom] using e
  | cons y ys ih =>
      rcases List.cons_perm_iff_perm_erase.mp h with ⟨hm,hp⟩
      simp only [pathFrom, Bool.and_eq_true] at e
      rcases e with ⟨hy,he⟩
      have hx := ih hp he
      simp only [List.length_cons, cycleSearch]
      exact List.any_eq_true.mpr ⟨y,hm,by rw [hy,hx]; decide⟩

theorem searchSound (param fuel cur : Nat) (xs : List Nat)
    (h : cycleSearch param 1 fuel cur xs = true) :
    ∃ ys : List Nat, ys.Perm xs ∧ pathFrom param cur ys = true := by
  induction fuel generalizing cur xs with
  | zero =>
      simp only [cycleSearch, Bool.and_eq_true] at h
      have hn := List.isEmpty_iff.mp h.1
      subst xs
      exact ⟨[], List.Perm.nil, h.2⟩
  | succ fuel ih =>
      simp only [cycleSearch] at h
      rcases List.any_eq_true.mp h with ⟨y,hy,he⟩
      simp only [Bool.and_eq_true] at he
      rcases he with ⟨he,hs⟩
      rcases ih y (xs.erase y) hs with ⟨ys,hp,hf⟩
      exact ⟨y::ys, List.cons_perm_iff_perm_erase.mpr ⟨hy,hp⟩, by simp [pathFrom,he,hf]⟩

theorem noAnchoredCircleAtElevenShiftTwo :
    ¬ ∃ interior : List Nat, interior.Perm (List.range' 2 9) ∧ pathFrom 2 1 interior = true := by
  intro ⟨interior,hp,hf⟩
  have hc := searchComplete 2 hp hf
  have hr : interior.length = 9 := by
    exact hp.length_eq.trans (by decide)
  rw [hr] at hc
  have hn : cycleSearch 2 1 9 1 (List.range' 2 9) = false := by native_decide
  rw [hn] at hc
  contradiction

#print axioms noAnchoredCircleAtElevenShiftTwo
