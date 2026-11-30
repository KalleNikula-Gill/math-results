import Std

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem split_divisor_count (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (p*q-1)+1 = ((p-1)+1)*((q-1)+1) := by
  have h := Nat.mul_pos (show 0 < p by omega) (show 0 < q by omega)
  rw [show p*q-1+1 = p*q by omega, show p-1+1=p by omega, show q-1+1=q by omega]

theorem split_value_eq (u p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    u^(p*q-1) = u^(p-1)*(u^p)^(q-1) := by
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  have hpq : p*q = p*(q-1)+p := by
    calc
      p*q = p*((q-1)+1) := by rw [show q-1+1=q by omega]
      _ = _ := by simp [Nat.mul_add]
  omega

theorem split_value_lt (u v p q : Nat) (hu : 0 < u) (hp : 1 ≤ p) (hq : 1 < q)
    (hv : v < u^p) : u^(p-1)*v^(q-1) < u^(p*q-1) := by
  rw [split_value_eq u p q hp (by omega)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hv (by omega)) (Nat.pow_pos hu)

theorem merge_value_lt (u v p : Nat) (hu : 0 < u) (hp : 1 < p) (hv : u^p < v) :
    u^(p*p-1) < u^(p-1)*v^(p-1) := by
  rw [split_value_eq u p p (by omega) (by omega)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hv (by omega)) (Nat.pow_pos hu)

theorem local_exchange_criterion (u v p : Nat) (hu : 0 < u) (hp : 1 < p)
    (hv : u^p < v) :
    (u^(p*p-1) < u^(p-1)*v^(p-1)) ∧
    ((p*p-1)+1 = ((p-1)+1)*((p-1)+1)) :=
  ⟨merge_value_lt u v p hu hp hv, split_divisor_count p p (by omega) (by omega)⟩
