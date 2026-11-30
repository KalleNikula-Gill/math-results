import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

namespace FactorialFamily

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem evenVal (h : ℕ) : padicValNat 2 (2^h).factorial + 1 = 2^h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [pow_succ', padicValNat_factorial_mul]
    omega

private theorem oddVal (h : ℕ) : padicValNat 2 (2^h-1).factorial + h + 1 = 2^h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hpos : 0 < (2:ℕ)^h := by positivity
    conv_lhs =>
      rw [show (2:ℕ)^(h+1)-1 = 2*(2^h-1)+1 by rw [pow_succ']; omega]
    rw [padicValNat_factorial_mul_add _ (by decide : 1 < 2), padicValNat_factorial_mul,
      pow_succ']
    omega

private theorem centralSquareDvd (m : ℕ) : m.factorial^2 ∣ (m+m).factorial := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial m m, mul_assoc, pow_two]
  exact dvd_mul_left _ _

theorem exactThreshold (h t : ℕ) (hh : 0 < h) :
    t.factorial^2 ∣ (2*(2^h-1)).factorial ↔ t ≤ 2^h-1 := by
  have hp : 0 < (2:ℕ)^h := by positivity
  constructor
  · intro hd
    by_contra! hn
    have hf : (2^h).factorial ∣ t.factorial := Nat.factorial_dvd_factorial (by omega)
    have hs : ((2^h).factorial)^2 ∣ (2*(2^h-1)).factorial :=
      dvd_trans (pow_dvd_pow_of_dvd hf _) hd
    have ha : 2 ^ (padicValNat 2 (((2^h).factorial)^2)) ∣ (2*(2^h-1)).factorial :=
      dvd_trans pow_padicValNat_dvd hs
    have hv := (padicValNat_dvd_iff_le (p := 2) (Nat.factorial_ne_zero _)).mp ha
    rw [pow_two, padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      padicValNat_factorial_mul] at hv
    have he := evenVal h
    have ho := oddVal h
    omega
  · intro hle
    exact dvd_trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hle) _)
      (by simpa [two_mul] using centralSquareDvd (2^h-1))

private theorem pow_two_mem (k : ℕ) (hk : 2 ≤ k) : 4 ≤ (2:ℕ)^k := by
  calc
    4 = (2:ℕ)^2 := by norm_num
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk

private theorem notPrimeAtMidpoint (k : ℕ) (hk : 2 ≤ k) :
    ¬ Nat.Prime (2^(k+k)-1) := by
  have hm := pow_two_mem k hk
  have eq : 2^(k+k)-1 = (2^k-1)*(2^k+1) := by
    rw [pow_add, Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  rw [eq]
  exact fun h => (Nat.prime_mul_iff.mp h).elim (fun h => by omega) (fun h => by omega)

private theorem notPrimeAboveMidpoint (k : ℕ) (hk : 2 ≤ k) :
    ¬ Nat.Prime (2^(k+k)) := by
  have hm := pow_two_mem k hk
  rw [pow_add]
  exact fun h => (Nat.prime_mul_iff.mp h).elim (fun h => by omega) (fun h => by omega)

theorem formulaFails (k p : ℕ) (hk : 2 ≤ k) (hprime : Nat.Prime p)
    (hle : 2^(k+k)-1 ≤ p) :
    ¬ (p-1).factorial^2 ∣ (2*(2^(k+k)-1)).factorial := by
  have hpos : 0 < (2:ℕ)^(k+k) := by positivity
  have h₁ : p ≠ 2^(k+k)-1 := by
    intro e; exact notPrimeAtMidpoint k hk (e ▸ hprime)
  have h₂ : p ≠ 2^(k+k) := by
    intro e; exact notPrimeAboveMidpoint k hk (e ▸ hprime)
  rw [exactThreshold _ _ (by omega)]
  omega

/-- Counterexamples exist beyond every bound, with maximal feasible factorial index `n/2`.
The prime need not be the first one: every prime at least `n/2` gives a failing candidate. -/
theorem arbitrarilyLargeCounterexamples (bound : ℕ) :
    ∃ n : ℕ, bound ≤ n ∧ n % 2 = 0 ∧
      (∀ t : ℕ, t.factorial^2 ∣ n.factorial ↔ t ≤ n/2) ∧
      (∀ p : ℕ, p.Prime → n/2 ≤ p → ¬ (p-1).factorial^2 ∣ n.factorial) := by
  let k := bound+2
  have hk : 2 ≤ k := by simp [k]
  have hb : bound ≤ 2^(k+k)-1 := by
    have h := (Nat.lt_two_pow_self : k+k < 2^(k+k))
    omega
  refine ⟨2*(2^(k+k)-1), by omega, by omega, ?_, ?_⟩
  · intro t
    have h : 2*(2^(k+k)-1)/2 = 2^(k+k)-1 := by omega
    rw [h]
    exact exactThreshold _ _ (by omega)
  · intro p hp h
    have hd : 2*(2^(k+k)-1)/2 = 2^(k+k)-1 := by omega
    rw [hd] at h
    exact formulaFails k p hk hp h

private theorem longCompositeInterval (B : ℕ) :
    ∀ i ≤ B+1, ¬ Nat.Prime (2^((1+(B+4).factorial)+(1+(B+4).factorial))-1+i) := by
  let k := 1+(B+4).factorial
  let M := 2^(k+k)
  intro i hi
  change ¬ Nat.Prime (M-1+i)
  let q := (3+i).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ 3+i := Nat.minFac_dvd (3+i)
  have hqle : q ≤ 3+i := Nat.minFac_le (by omega)
  have hk : B+4 ≤ k := by
    dsimp [k]
    have := Nat.self_le_factorial (B+4)
    omega
  have hM : M > 1 := by
    dsimp [M]
    exact one_lt_pow₀ (by decide) (by omega)
  have hMbig : B+4 < M-1 := by
    have := (Nat.lt_two_pow_self : k+k < 2^(k+k))
    change k+k < M at this
    omega
  have hpow : (M : ZMod q) = 4 := by
    by_cases h : q=2
    · rw [h]
      have hM' : 2 ∣ M := dvd_pow_self _ (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hM']
      decide
    · have hqf : Fact q.Prime := ⟨hq⟩
      have htwo : (2:ZMod q) ≠ 0 := by
        intro hz
        have hd' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
        have he := Nat.prime_two.eq_one_or_self_of_dvd q hd'
        have := hq.two_le
        omega
      have hqtwo := hq.two_le
      have hqf' : q-1 ∣ (B+4).factorial :=
        Nat.dvd_factorial (by omega) (by omega)
      rcases hqf' with ⟨r,hr⟩
      have hkr : k+k = 2+(q-1)*(r+r) := by
        simp only [k,hr,mul_add]
        omega
      rw [show (M : ZMod q) = (2 : ZMod q)^(k+k) by simp [M], hkr, pow_add, pow_mul,
        ZMod.pow_card_sub_one_eq_one htwo, one_pow, mul_one]
      norm_num
  have hx : q ∣ M-1+i := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ M by omega), hpow]
    have hy := (ZMod.natCast_eq_zero_iff (3+i) q).mpr hd
    push_cast at hy
    convert hy using 1; ring
  intro hp
  have e := hp.eq_one_or_self_of_dvd q hx
  have := hq.two_le
  omega

theorem unboundedError (B : ℕ) :
    ∃ n : ℕ, n % 2 = 0 ∧
      (∀ t : ℕ, t.factorial^2 ∣ n.factorial ↔ t ≤ n/2) ∧
      (∀ p : ℕ, p.Prime → n/2 ≤ p → n/2 + B + 1 ≤ p-1) := by
  let k := 1+(B+4).factorial
  let m := 2^(k+k)-1
  have hhalf : 2*m/2=m := by omega
  refine ⟨2*m, by omega, ?_, ?_⟩
  · intro t
    rw [hhalf]
    exact exactThreshold (k+k) t (by simp [k])
  · intro p hp hp'
    rw [hhalf] at hp' ⊢
    by_contra! hh
    have hi : p-m ≤ B+1 := by omega
    have hnp := longCompositeInterval B (p-m) hi
    change ¬ Nat.Prime (m+(p-m)) at hnp
    rw [Nat.add_sub_of_le hp'] at hnp
    exact hnp hp

#print axioms unboundedError
#print axioms arbitrarilyLargeCounterexamples
#print axioms exactThreshold
#print axioms formulaFails
end FactorialFamily
