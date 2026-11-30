
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace SunPrimeNorm
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
/-- Repeated squaring, so the modular Lucas computations never construct
the integer 7 raised to a 205-digit exponent. -/
def fastPow {M : Type*} [Monoid M] (x : M) (e : Nat) : M :=
  if h : e = 0 then 1 else
  let y := fastPow x (e/2)
  if e % 2 = 0 then y*y else y*y*x
termination_by e
decreasing_by omega

theorem fastPow_eq {M : Type*} [Monoid M] (x : M) (e : Nat) : fastPow x e = x^e := by
  unfold fastPow
  split
  · next h => simp [h]
  · next h =>
    rw [fastPow_eq x (e/2)]
    split
    · rw [← pow_add]
      congr 1
      omega
    · dsimp only
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
termination_by e
decreasing_by omega

/-- An inert prime cannot divide a quadratic norm exactly once. -/
theorem norm_dvd_square {q : Nat} [Fact q.Prime] (t x y : Nat)
    (hns : ¬IsSquare (-(t : ZMod q))) (hd : q ∣ x^2+t*y^2) :
    q^2 ∣ x^2+t*y^2 := by
  have hz := (ZMod.natCast_eq_zero_iff (x^2+t*y^2) q).2 hd
  push_cast at hz
  have hy : (y : ZMod q)=0 := by
    by_contra hny
    apply hns
    refine ⟨(x : ZMod q) / (y : ZMod q), ?_⟩
    field_simp
    linear_combination -hz
  have hx : (x : ZMod q)=0 := by
    rw [hy] at hz
    simp at hz
    exact hz
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff x q).1 hx
  obtain ⟨b,hb⟩ := (ZMod.natCast_eq_zero_iff y q).1 hy
  exact ⟨a^2+t*b^2, by rw [ha,hb]; ring⟩


def P : Nat := 16513710168167993383
def factors : List Nat := [2, 3, 7, 17, 719, 97571, 329683187]
def blockers : List Nat := [2, 23, 29, 17, 11, 89, 47, 587849, 41, 59, 383, 17, 23, 2966871143, 11, 101, 89, 252381431, 199751, 17, 78239177, 9221, 53, 23, 11, 257, 593, 89, 41, 47, 29, 71, 131, 2339, 11, 17, 19727, 31769, 89, 251, 173, 257, 14741, 17, 11, 23, 552833, 2027, 41, 83, 2566158887, 17, 47, 283193, 11, 51503, 23, 257, 29, 17]
def qFor (e : Fin 60) := blockers.getD e.val 0

private theorem factors_exact : (P-1).primeFactorsList = factors := by native_decide
private theorem lucasFermat : fastPow (3 : ZMod P) (P-1) = 1 := by native_decide
private theorem lucasFactors : factors.all (fun q => fastPow (3 : ZMod P) ((P-1)/q) != 1) = true := by
  native_decide

theorem P_prime : P.Prime := by
  apply lucas_primality P 3
  · simpa only [fastPow_eq] using lucasFermat
  intro q hq hd
  have hm : q ∈ (P-1).primeFactorsList :=
    (Nat.mem_primeFactorsList (by native_decide : P-1 ≠ 0)).2 ⟨hq,hd⟩
  rw [factors_exact] at hm
  have hz := List.all_eq_true.mp lucasFactors q hm
  simpa [fastPow_eq] using hz

private theorem mod16gap : ∀ a b : Fin 16,
    (a.val^2+3*b.val^2)%16 ≠ 8 := by native_decide

private theorem modnorm (x y n : Nat) :
    (x^2 + 3*y^2) % n = ((x % n)^2 + 3*(y % n)^2) % n := by
  calc
    _ = (x^2 % n + ((3 % n) * (y^2 % n)) % n) % n := by
      rw [Nat.add_mod, Nat.mul_mod 3]
    _ = _ := by
      rw [Nat.pow_mod x, Nat.pow_mod y]
      rw [Nat.add_mod ((x % n)^2) (3*(y % n)^2), Nat.mul_mod 3]

private theorem zero_shift (x y : Nat) : P ≠ x^2+3*y^2+15 := by
  intro h
  have z : P-15 = x^2+3*y^2 := by omega
  have eq16 := congrArg (fun z : Nat => z%16) z
  change (P-15)%16 = (x^2 + 3*y^2)%16 at eq16
  have modP : (P-15)%16 = 8 := by native_decide
  rw [modP,modnorm] at eq16
  exact mod16gap ⟨x%16, Nat.mod_lt _ (by decide)⟩ ⟨y%16, Nat.mod_lt _ (by decide)⟩ eq16.symm

private theorem blocker_checks : ∀ e : Fin 60, e.val ≠ 0 →
    let q := qFor e
    let n := P-15*2^e.val
    q.Prime ∧ (-(3:ZMod q)) ≠ 0 ∧ fastPow (-(3 : ZMod q)) (q/2) ≠ 1 ∧
      q ∣ n ∧ ¬q^2 ∣ n := by native_decide

theorem no_representation (x y e : Nat) : P ≠ x^2+3*y^2+15*2^e := by
  by_cases h0 : e=0
  · subst e
    simpa using zero_shift x y
  by_cases h60 : e < 60
  · intro h
    let f : Fin 60 := ⟨e,h60⟩
    let q := qFor f
    have z : P-15*2^e = x^2+3*y^2 := by omega
    obtain ⟨hq,h3,hEuler,hd,hd2⟩ := blocker_checks f h0
    change q.Prime at hq
    letI : Fact q.Prime := ⟨hq⟩
    change q ∣ P-15*2^e at hd
    change ¬q^2 ∣ P-15*2^e at hd2
    change (-(3 : ZMod q)) ≠ 0 at h3
    change fastPow (-(3 : ZMod q)) (q/2) ≠ 1 at hEuler
    rw [fastPow_eq] at hEuler
    have ns : ¬IsSquare (-(3 : ZMod q)) := fun hs => hEuler ((ZMod.euler_criterion q h3).mp hs)
    rw [z] at hd hd2
    exact hd2 (norm_dvd_square 3 x y ns hd)
  · have pbig : P < 15*2^60 := by native_decide
    have hpow : 2^60 ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem counterexample :
    P.Prime ∧ 7 < P ∧ P%12=7 ∧ ∀ x y e : Nat, P ≠ x^2+3*y^2+15*2^e := by
  exact ⟨P_prime, by native_decide, by native_decide, no_representation⟩

#print axioms counterexample
end SunPrimeNorm
