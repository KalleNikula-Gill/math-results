import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace MurthyGap

def signature (n : Nat) : Multiset Nat := n.primeFactors.val.map n.factorization

def eligible (a b : Nat) : Prop := a < b ∧ a.Coprime b ∧ signature a ≠ signature b

instance (a b : Nat) : Decidable (eligible a b) := by
  unfold eligible
  infer_instance

def step (a b : Nat) : Prop := eligible a b ∧ ∀ c : Nat, c < b → ¬ eligible a c

theorem signature_prime {p : Nat} (hp : p.Prime) : signature p = {1} := by
  unfold signature
  rw [← Nat.support_factorization, hp.factorization]
  rw [Finsupp.support_single_ne_zero _ (by decide : (1:Nat) ≠ 0)]
  simp

theorem prime_of_signature {n : Nat} (hn : n ≠ 0) (h : signature n = {1}) : n.Prime := by
  have hsize : n.primeFactors.card = 1 := by
    have h' := congrArg Multiset.card h
    simpa [signature] using h'
  obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hsize
  have hmem : p ∈ n.primeFactors := by simp [hs]
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hval : n.factorization p = 1 := by
    have h' := h
    unfold signature at h'
    rw [hs] at h'
    simpa using h'
  have fac := Nat.factorization_prod_pow_eq_self hn
  unfold Finsupp.prod at fac
  rw [Nat.support_factorization, hs, Finset.prod_singleton, hval] at fac
  have hn' : p = n := by simpa using fac
  exact hn' ▸ hp

theorem coprime_succ (n : Nat) : n.Coprime (n+1) := by
  show n.gcd (n+1) = 1
  have h₁ := Nat.gcd_dvd_right n (n+1)
  have h₂ := Nat.gcd_dvd_left n (n+1)
  have h₃ := Nat.dvd_sub h₁ h₂
  simpa only [Nat.add_sub_cancel_left, Nat.dvd_one] using h₃

theorem next_eligible_bounded {x p : Nat} (hx : 9 ≤ x) (hp : p.Prime) (hlt : x < p) :
    ∃ y, y ≤ p ∧ eligible x y := by
  by_cases hxp : x.Prime
  · refine ⟨x+1, by omega, by omega, coprime_succ _, ?_⟩
    rw [signature_prime hxp]
    intro h
    have hPrime := prime_of_signature (show x+1 ≠ 0 by omega) h.symm
    have hOdd := hxp.eq_two_or_odd
    have hd : 2 ∣ x+1 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases Nat.prime_def.mp hPrime |>.2 2 hd with htwo | htwo <;> omega
  · refine ⟨p, Nat.le_refl _, hlt, ?_, ?_⟩
    · apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have := Nat.le_of_dvd (show x > 0 by omega) hd
      omega
    · rw [signature_prime hp]
      exact fun he => hxp (prime_of_signature (by omega) he)

inductive Reaches : Nat → Prop
  | root : Reaches 1
  | advance {a b : Nat} : Reaches a → step a b → Reaches b

theorem first_step : step 1 2 := by
  refine ⟨by native_decide, ?_⟩
  intro c hc he
  have h := he.1
  omega

theorem second_step : step 2 9 := by
  refine ⟨by native_decide, ?_⟩
  intro c hc
  by_cases hc₂ : c ≤ 2
  · intro he
    have h := he.1
    omega
  · interval_cases c <;> native_decide

theorem all_large_primes_reached {p : Nat} (hp : p.Prime) (hp₀ : 9 ≤ p) : Reaches p := by
  have h9 : Reaches 9 := .advance (.advance .root first_step) second_step
  suffices goal : ∀ d x : Nat, 9 ≤ x → x ≤ p → p-x = d → Reaches x → Reaches p from
    goal (p-9) 9 (by omega) hp₀ rfl h9
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x hx hxle hdx hreach
    by_cases hxp : x = p
    · simpa [hxp] using hreach
    · have hex := next_eligible_bounded hx hp (by omega)
      have hnonempty : ∃ y, eligible x y := ⟨hex.choose, hex.choose_spec.2⟩
      let y := Nat.find hnonempty
      have hy : eligible x y := Nat.find_spec hnonempty
      have hy₀ : y ≤ p := (Nat.find_min' hnonempty hex.choose_spec.2).trans hex.choose_spec.1
      have hxy := hy.1
      exact ih (p-y) (by omega) y (by omega) hy₀ rfl
        (.advance hreach ⟨hy, fun _ hc => Nat.find_min hnonempty hc⟩)

def x : Nat := 14986230
def y : Nat := 14986241

theorem predecessor_reached : Reaches (x-1) :=
  all_large_primes_reached (by native_decide) (by decide)

theorem step_to_x : step (x-1) x := by
  refine ⟨by native_decide, ?_⟩
  intro c hc he
  have h := he.1
  omega

theorem step_to_y : step x y := by
  refine ⟨by native_decide, ?_⟩
  intro c hc
  by_cases hcₓ : c ≤ x
  · intro he
    have h := he.1
    omega
  · change c < 14986241 at hc
    change ¬c ≤ 14986230 at hcₓ
    simp only [not_le] at hcₓ
    interval_cases c <;> native_decide

/-- An actual reachable greedy step violates the conjectured maximum. -/
theorem murthy_gap_eleven : ∃ a b, Reaches a ∧ step a b ∧ b-a = 11 :=
  ⟨x, y, .advance predecessor_reached step_to_x, step_to_y, by decide⟩

#print axioms murthy_gap_eleven

end MurthyGap
