import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Tactic

namespace SongDivisorCount
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 400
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

def P : Nat := 2^346*3^210+1
def p : Nat := 2^347*3^210+1

private theorem q_two_or_three {q a b : Nat} (hq : q.Prime)
    (h : q ∣ 2^a*3^b) : q=2 ∨ q=3 := by
  rcases hq.dvd_mul.mp h with h₂ | h₃
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h₂))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h₃))

private theorem lucasP : fastPow (7 : ZMod P) (P-1) = 1 ∧
    fastPow (7 : ZMod P) ((P-1)/2) ≠ 1 ∧
    fastPow (7 : ZMod P) ((P-1)/3) ≠ 1 := by native_decide

private theorem lucasp : fastPow (7 : ZMod p) (p-1) = 1 ∧
    fastPow (7 : ZMod p) ((p-1)/2) ≠ 1 ∧
    fastPow (7 : ZMod p) ((p-1)/3) ≠ 1 := by native_decide

theorem P_prime : P.Prime := by
  apply lucas_primality P 7
  · simpa only [fastPow_eq] using lucasP.1
  intro q hq hd
  have hP : P-1 = 2^346*3^210 := by native_decide
  rw [hP] at hd
  rcases q_two_or_three hq hd with rfl | rfl
  · simpa only [fastPow_eq] using lucasP.2.1
  · simpa only [fastPow_eq] using lucasP.2.2

theorem p_prime : p.Prime := by
  apply lucas_primality p 7
  · simpa only [fastPow_eq] using lucasp.1
  intro q hq hd
  have hp : p-1 = 2^347*3^210 := by native_decide
  rw [hp] at hd
  rcases q_two_or_three hq hd with rfl | rfl
  · simpa only [fastPow_eq] using lucasp.2.1
  · simpa only [fastPow_eq] using lucasp.2.2

theorem divisor_count : (p^2 - 1).divisors.card = 147278 := by
  have fac : p^2-1 = (2^348*3^210)*P := by native_decide
  have h1 : Nat.Coprime (2^348*3^210) P := by native_decide
  have h2 : Nat.Coprime (2^348) (3^210) := by native_decide
  rw [fac,h1.card_divisors_mul,h2.card_divisors_mul]
  rw [← ArithmeticFunction.sigma_zero_apply, ← ArithmeticFunction.sigma_zero_apply,
      ← ArithmeticFunction.sigma_zero_apply]
  have eP : ArithmeticFunction.sigma 0 P = 2 := by
    simpa only [pow_one] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) P_prime
  rw [ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_three,eP]

theorem counterexample :
    p.Prime ∧ ((p^2-1).divisors.card).primeFactorsList.length = 3 ∧
    518 < (p^2-1).divisors.card := by
  refine ⟨p_prime, ?_⟩
  rw [divisor_count]
  native_decide

#print axioms fastPow_eq
#print axioms P_prime
#print axioms p_prime
#print axioms divisor_count
#print axioms counterexample
end SongDivisorCount
