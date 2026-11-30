import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Tactic

namespace BertokHajdu

theorem bound_two (h : ℕ) (hh : 5 ≤ h) : h < 2^(h-2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show 5+k-2 = 3+k by omega]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 3 + (k+1) = (3+k)+1 by omega, pow_succ]
    omega

theorem bound_three (h : ℕ) (hh : 5 ≤ h) : 3*h < 2*3^(h-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show 5+k-1 = 4+k by omega]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 4 + (k+1) = (4+k)+1 by omega, pow_succ]
    omega

theorem no_global_of_order (x y z : ℕ) (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z)
    (ordTwo : ∀ h, 5 ≤ h → h ≤ x → h ≤ y → h ≤ z →
      2^x + 3^y = 6^z + 1 → 2*3^(h-1) ∣ x)
    (ordThree : ∀ h, 5 ≤ h → h ≤ x → h ≤ y → h ≤ z →
      2^x + 3^y = 6^z + 1 → 2^(h-2) ∣ y) :
    2^x + 3^y ≠ 6^z + 1 := by
  intro eq
  let h := min x (min y z)
  have h5 : 5 ≤ h := le_min hx (le_min hy hz)
  have hX : h ≤ x := min_le_left _ _
  have hY : h ≤ y := le_trans (min_le_right _ _) (min_le_left _ _)
  have hZ : h ≤ z := le_trans (min_le_right _ _) (min_le_right _ _)
  have h₁ := Nat.le_of_dvd (by omega : 0 < x) (ordTwo h h5 hX hY hZ eq)
  have h₂ := Nat.le_of_dvd (by omega : 0 < y) (ordThree h h5 hX hY hZ eq)
  have xlarge := (bound_three h h5).trans_le h₁
  have ylarge := (bound_two h h5).trans_le h₂
  have zmin : h = z := by
    unfold h at *
    omega
  have threepos : 1 < (3:ℕ)^y := one_lt_pow₀ (by decide) (by omega)
  have hxlt : 2^x < 6^z := by omega
  have hzlt : (6:ℕ)^z < 2^(3*z) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have xlt : x < 3*z := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (hxlt.trans hzlt)
  omega

private theorem even_of_base {a m n : ℕ} (h1 : a ≠ 1)
    (ha : a < m) (hm : 1 < m) (hs : a^2 ≡ 1 [MOD m])
    (h : a^n ≡ 1 [MOD m]) : Even n := by
  by_contra hn
  have hn' : n = 2*(n/2)+1 := by
    rw [even_iff_two_dvd] at hn
    omega
  have hpow : a ^ (2*(n/2)) ≡ 1 [MOD m] := by
    rw [pow_mul]
    simpa using hs.pow (n/2)
  have hr : a^n ≡ a [MOD m] := by
    conv_lhs => rw [hn', pow_succ]
    simpa using hpow.mul (Nat.ModEq.refl a)
  have he : a ≡ 1 [MOD m] := hr.symm.trans h
  exact h1 (by simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hm] using he)

private theorem small_pow_eq_one {p a b z h : ℕ} (hab : a+b = z+1)
    (hb : p^h ∣ b) (hz : p^h ∣ z) : a ≡ 1 [MOD p^h] := by
  apply Nat.ModEq.add_right_cancel (hb.modEq_zero_nat.trans hz.zero_modEq_nat)
  rw [hab, add_comm z 1]

private theorem two_order {x y z h : ℕ} (hh : 5 ≤ h) (hx : h ≤ x) (hy : h ≤ y)
    (hz : h ≤ z) (eq : 2^x+3^y = 6^z+1) : 2*3^(h-1) ∣ x := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm : (2:ℕ)^x ≡ 1 [MOD 3^h] := small_pow_eq_one eq
    (pow_dvd_pow 3 hy) (pow_dvd_pow_of_dvd_of_le (by decide : (3:ℕ) ∣ 6) hz)
  have hmod := hm.of_dvd (show 3 ∣ 3^h from by
    simpa only [pow_one] using (pow_dvd_pow 3 (by omega : 1 ≤ h)))
  obtain ⟨k, hk⟩ := even_of_base (by decide) (by decide) (by decide)
    (by decide : (2:ℕ)^2 ≡ 1 [MOD 3]) hmod
  have hxk : x = 2*k := by omega
  have hk0 : k ≠ 0 := by omega
  rw [hxk, pow_mul] at hm
  change (4:ℕ)^k ≡ 1 [MOD 3^h] at hm
  have lt : 1 < (4:ℕ)^k := one_lt_pow₀ (by decide) hk0
  have hd : 3^h ∣ (4:ℕ)^k-1 := (Nat.modEq_iff_dvd' lt.le).1 hm.symm
  have vle := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt lt)).1 hd
  have lte := padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1) (by decide)
    (by decide) (by decide) (by decide) hk0
  simp at lte
  have ek : 3^(h-1) ∣ k := (padicValNat_dvd_iff_le hk0).2 (by omega)
  rw [hxk]
  exact Nat.mul_dvd_mul_left 2 ek

private theorem three_order {x y z h : ℕ} (hh : 5 ≤ h) (hx : h ≤ x) (hy : h ≤ y)
    (hz : h ≤ z) (eq : 2^x+3^y = 6^z+1) : 2^(h-2) ∣ y := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hm : (3:ℕ)^y ≡ 1 [MOD 2^h] := small_pow_eq_one (by simpa [add_comm] using eq)
    (pow_dvd_pow 2 hx) (pow_dvd_pow_of_dvd_of_le (by decide : (2:ℕ) ∣ 6) hz)
  have hmod := hm.of_dvd (show 4 ∣ 2^h from by
    simpa using (pow_dvd_pow 2 (by omega : 2 ≤ h)))
  have he := even_of_base (by decide) (by decide) (by decide)
    (by decide : (3:ℕ)^2 ≡ 1 [MOD 4]) hmod
  have hy0 : y ≠ 0 := by omega
  have lt : 1 < (3:ℕ)^y := one_lt_pow₀ (by decide) hy0
  have hd : 2^h ∣ (3:ℕ)^y-1 := (Nat.modEq_iff_dvd' lt.le).1 hm.symm
  have vle := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt lt)).1 hd
  have lte := padicValNat.pow_two_sub_pow (x:=3) (y:=1)
    (by decide) (by decide) (by decide) hy0 he
  have v4 : padicValNat 2 4 = 2 := padicValNat.prime_pow (p:=2) 2
  simp [v4] at lte
  exact (padicValNat_dvd_iff_le hy0).2 (by omega)

theorem no_global (x y z : ℕ) (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) :
    2^x+3^y ≠ 6^z+1 :=
  no_global_of_order x y z hx hy hz
    (fun _ hh hx hy hz eq => two_order hh hx hy hz eq)
    (fun _ hh hx hy hz eq => three_order hh hx hy hz eq)

theorem everywhere_local (m : ℕ) (hm : 2 ≤ m) :
    ∃ t : ℕ, 5 ≤ t ∧ 2^t+3^t ≡ 6^t+1 [MOD m] := by
  let t := 5 * Nat.totient m
  have ht : 5 ≤ t := by have := Nat.totient_pos.mpr (show 0 < m by omega); dsimp [t]; omega
  refine ⟨t, ht, ?_⟩
  let A := (2:ℕ)^t
  let B := (3:ℕ)^t
  have hA : 1 ≤ A := by dsimp [A]; exact Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hB : 1 ≤ B := by dsimp [B]; exact Nat.succ_le_of_lt (pow_pos (by decide) _)
  have he : (A-1)*(B-1)+(A+B) = A*B+1 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hA
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hB
    rw [ha, hb, show 1+a-1=a by omega, show 1+b-1=b by omega]
    ring
  change A+B ≡ 6^t + 1 [MOD m]
  rw [show 6^t = A*B from (mul_pow 2 3 t)]
  rw [← he]
  conv_lhs => rw [← zero_add (A+B)]
  apply Nat.ModEq.add_right (A+B)
  apply Dvd.dvd.zero_modEq_nat
  exact (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 (by
    intro p k hp hpk
    have htd : Nat.totient (p^k) ∣ t :=
      (Nat.totient_dvd_of_dvd hpk).trans (dvd_mul_left _ _)
    obtain ⟨u, hu⟩ := htd
    have aux (a : ℕ) (ha : a.Coprime (p^k)) : a^t ≡ 1 [MOD p^k] := by
      rw [hu, pow_mul]
      simpa using (Nat.ModEq.pow_totient ha).pow u
    by_cases hp2 : p = 2
    · subst p
      have hc : Nat.Coprime 3 (2^k) := (show Nat.Coprime 3 2 by decide).pow_right _
      exact dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' hB).1 (aux 3 hc).symm) _
    · have hc : Nat.Coprime 2 (p^k) := ((hp.coprime_iff_not_dvd.mpr
        (fun d => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 d))).symm).pow_right _
      exact dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' hA).1 (aux 2 hc).symm) _)

theorem counterexample :
    (∀ x y z : ℕ, 32*2^x + 243*3^y ≠ 7776*6^z+1) ∧
    (∀ m : ℕ, 2 ≤ m → ∃ x y z : ℕ, 32*2^x+243*3^y ≡ 7776*6^z+1 [MOD m]) := by
  constructor
  · intro x y z h
    apply no_global (5+x) (5+y) (5+z) (by omega) (by omega) (by omega)
    simpa [pow_add, show (2:ℕ)^5 = 32 by decide, show (3:ℕ)^5 = 243 by decide,
      show (6:ℕ)^5 = 7776 by decide] using h
  · intro m hm
    obtain ⟨t, ht, hc⟩ := everywhere_local m hm
    have he : t = 5 + (t-5) := by omega
    conv at hc => lhs; rw [he]
    conv at hc => rhs; rw [he]
    exact ⟨t-5,t-5,t-5, by
      simpa [pow_add, show (2:ℕ)^5 = 32 by decide, show (3:ℕ)^5 = 243 by decide,
        show (6:ℕ)^5 = 7776 by decide] using hc⟩

#print axioms counterexample
end BertokHajdu
