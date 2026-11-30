import Std

namespace DecimalOffsets

/-- Composite in the sense of possessing a proper, nontrivial divisor. -/
def Composite (n : Nat) : Prop := ∃ d : Nat, 1 < d ∧ d < n ∧ d ∣ n
def stride : Nat := 1111110
def off (b : Bool) : Nat := if b then 46927 else 9351
def divisor (b : Bool) (i : Fin 6) : Nat :=
  if i.val = 0 then 7 else if i.val = 1 then 11 else
  if i.val = 2 then (if b then 37 else 13) else
  if i.val = 3 then 11 else if i.val = 4 then (if b then 13 else 37) else 11

theorem table (b : Bool) (i : Fin 6) :
    1 < divisor b i ∧ divisor b i < off b ∧
    stride % divisor b i = 0 ∧
    10^6 % divisor b i = 1 ∧
    (10^i.val + off b) % divisor b i = 0 := by
  have h : ∀ (b : Bool) (i : Fin 6),
    1 < divisor b i ∧ divisor b i < off b ∧ stride % divisor b i = 0 ∧
    10^6 % divisor b i = 1 ∧ (10^i.val + off b) % divisor b i = 0 := by
    decide
  exact h b i

private theorem powmodOne (a p q : Nat) (hp : 1 < p) (ha : a % p = 1) :
    a^q % p = 1 := by
  induction q with
  | zero => simpa using Nat.mod_eq_of_lt hp
  | succ q ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ha]
    simpa using Nat.mod_eq_of_lt hp

theorem no_prime (b : Bool) (j k : Nat) :
    Composite (10^k + (off b + stride*j)) := by
  let i : Fin 6 := ⟨k%6, Nat.mod_lt _ (by decide)⟩
  let p := divisor b i
  obtain ⟨hp, hOff, hStride, hPow, hBase⟩ := table b i
  change 1 < p at hp
  change p < off b at hOff
  change stride % p = 0 at hStride
  change 10^6 % p = 1 at hPow
  change (10^i.val + off b) % p = 0 at hBase
  have hk : k = 6*(k/6) + i.val := (Nat.div_add_mod k 6).symm
  have hkmod : (10^k) % p = (10^i.val) % p := by
    rw [hk, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, powmodOne _ _ _ hp hPow,
        Nat.one_mul, Nat.mod_mod]
  have hm : (stride*j) % p = 0 := by rw [Nat.mul_mod, hStride, Nat.zero_mul, Nat.zero_mod]
  refine ⟨p, hp, Nat.lt_of_lt_of_le hOff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)), Nat.dvd_of_mod_eq_zero ?_⟩
  calc
   (10^k + (off b + stride*j)) % p
      = (10^k + off b + stride*j) % p := by rw [Nat.add_assoc]
   _ = (((10^k + off b) % p) + ((stride*j)%p)) % p := Nat.add_mod _ _ _
   _ = (10^k + off b) % p := by rw [hm, Nat.add_zero, Nat.mod_mod]
   _ = ((10^k)%p + off b%p) % p := Nat.add_mod _ _ _
   _ = ((10^i.val)%p + off b%p) % p := by rw [hkmod]
   _ = 0 := by rw [← Nat.add_mod]; exact hBase

theorem first_progression (j k : Nat) : Composite (10^k + (9351 + 1111110*j)) :=
  no_prime false j k

theorem second_progression (j k : Nat) : Composite (10^k + (46927 + 1111110*j)) :=
  no_prime true j k

theorem admissible (b : Bool) (j : Nat) :
    (off b + stride*j) % 2 = 1 ∧ (off b + stride*j) % 5 ≠ 0 ∧
    (off b + stride*j) % 3 ≠ 2 := by
  cases b <;> simp [off,stride] <;> omega

set_option exponentiation.threshold 1000000 in
theorem million_digit_offset :
    let r := 1111110*10^999993 + 46927
    10^999999 ≤ r ∧ r < 10^1000000 ∧ ∀ k, Composite (10^k+r) := by
  let Q := 10^999993
  have hQ : 1 ≤ Q := Nat.one_le_pow 999993 10 (by decide)
  have hlow : (10 : Nat)^999999 = Q * 10^6 := Nat.pow_add 10 999993 6
  have hhigh : (10 : Nat)^1000000 = Q * 10^7 := Nat.pow_add 10 999993 7
  refine ⟨?_,?_,?_⟩
  · rw [hlow]
    change Q*10^6 ≤ 1111110*Q+46927
    omega
  · rw [hhigh]
    change 1111110*Q+46927 < Q*10^7
    omega
  · intro k
    change Composite (10^k + (1111110*Q+46927))
    rw [Nat.add_comm (1111110*Q)]
    exact second_progression Q k

#print axioms first_progression
#print axioms second_progression
#print axioms admissible
#print axioms million_digit_offset

end DecimalOffsets
