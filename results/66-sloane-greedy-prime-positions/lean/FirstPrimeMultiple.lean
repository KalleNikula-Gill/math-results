import Mathlib

namespace SloaneSequence

def Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop := ∀ j ≤ i, a j ≠ q

def Greedy (a : ℕ → ℕ) : Prop :=
  ∀ i q, 0 < q → Fresh a i q → Nat.Coprime (a i) q →
    q ≠ a i+1 → a (i+1) ≤ q

private theorem eligible_prime (a : ℕ → ℕ) (i p : ℕ)
    (pp : Nat.Prime p) (hf : ∀ j ≤ i, ¬ p ∣ a j) :
    Fresh a i p ∧ Nat.Coprime (a i) p := by
  refine ⟨fun j hj e => hf j hj (e ▸ dvd_refl p), ?_⟩
  exact (pp.coprime_iff_not_dvd.mpr (hf i le_rfl)).symm

theorem exists_prime_multiple (a : ℕ → ℕ) (inj : Function.Injective a)
    (gre : Greedy a) (p : ℕ) (pp : Nat.Prime p) :
    ∃ j, p ∣ a j := by
  by_contra! h
  have hb : ∃ N, ∀ j, N ≤ j → p ≠ a j+1 := by
    by_cases ho : ∃ j, p = a j+1
    · obtain ⟨i, hi⟩ := ho
      refine ⟨i+1, fun j hj hje => ?_⟩
      have he : a i = a j := by omega
      have hji := inj he
      omega
    · push_neg at ho
      exact ⟨0, fun j _ => ho j⟩
  obtain ⟨N, hN⟩ := hb
  let map : ℕ → Fin (p+1) := fun j =>
    let i := N+j
    let hE := eligible_prime a i p pp (fun k _ => h k)
    ⟨a (i+1), Nat.lt_succ_of_le
      (gre i p pp.pos hE.1 hE.2 (hN i (by dsimp [i]; omega)))⟩
  have hmap : Function.Injective map := by
    intro i j he
    have hl : a (N+i+1) = a (N+j+1) := congrArg Fin.val he
    have hr := inj hl
    omega
  letI : Finite ℕ := Finite.of_injective map hmap
  exact not_finite ℕ

theorem first_multiple_is_prime (a : ℕ → ℕ) (h0 : a 0 = 1)
    (inj : Function.Injective a) (pos : ∀ i, 0 < a i)
    (gre : Greedy a) (p : ℕ) (pp : Nat.Prime p) :
    ∃ i, a i = p ∧ ∀ j < i, ¬ p ∣ a j := by
  classical
  let h := exists_prime_multiple a inj gre p pp
  let i := Nat.find h
  have hi : p ∣ a i := Nat.find_spec h
  have hmin : ∀ j < i, ¬ p ∣ a j := fun j hj => Nat.find_min h hj
  have hip : i ≠ 0 := by
    intro eq
    rw [eq, h0] at hi
    exact pp.ne_one (Nat.dvd_one.mp hi)
  obtain ⟨n, hn⟩ : ∃ n, i=n+1 := ⟨i-1, by omega⟩
  refine ⟨i, le_antisymm ?_ (Nat.le_of_dvd (pos i) hi), hmin⟩
  by_contra! hbad
  have h2p : 2*p ≤ a i := by
    obtain ⟨k, hk⟩ := hi
    have hk' : 2 ≤ k := by
      by_contra! ht
      interval_cases k <;> simp_all
    exact hk ▸ by simpa [mul_comm] using Nat.mul_le_mul_left p hk'
  rw [hn] at h2p
  have hp : 0 < p := pp.pos
  have hE := eligible_prime a n p pp (fun j hj => hmin j (by omega))
  have hpred : p = a n+1 := by
    by_contra hne
    have hgre := gre n p pp.pos hE.1 hE.2 hne
    omega
  obtain ⟨q, hq, hpq, hqp⟩ := Nat.bertrand p pp.ne_zero
  have hq' : q < 2*p := by
    by_contra! hbad'
    have htwo : q = 2*p := by omega
    have hd : 2 ∣ q := ⟨p, htwo⟩
    have hs := hq.eq_one_or_self_of_dvd 2 hd
    have hpp := pp.two_le
    omega
  have hqfresh : Fresh a n q := by
    intro j hj eq
    by_cases jzero : j=0
    · rw [jzero, h0] at eq
      omega
    · let k := j-1
      have hk : k+1 = j := by dsimp [k]; omega
      have hki : k < n := by omega
      have he := eligible_prime a k p pp (fun l hl => hmin l (by omega))
      have hne : p ≠ a k+1 := by
        intro hit
        have hn' : a k = a n := by omega
        exact (Nat.ne_of_lt hki) (inj hn')
      have hgre := gre k p pp.pos he.1 he.2 hne
      rw [hk] at hgre
      omega
  have hqcop : Nat.Coprime (a n) q := by
    refine (hq.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hh := Nat.le_of_dvd (pos n) hd
    omega
  have hqgre := gre n q hq.pos hqfresh hqcop (by omega)
  omega

#print axioms exists_prime_multiple
#print axioms first_multiple_is_prime
end SloaneSequence
