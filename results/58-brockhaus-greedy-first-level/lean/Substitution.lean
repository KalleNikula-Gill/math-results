import Std

namespace FirstOccurrence

def sub (a : Nat) : List Nat := List.replicate (a-1) 1 ++ [a+1]

def weight : List Nat → Nat
  | [] => 0
  | a::as => a + weight as

theorem weight_append (a b : List Nat) : weight (a++b) = weight a + weight b := by
  induction a with
  | nil => simp [weight]
  | cons a as ih => simp [weight, ih, Nat.add_assoc]

theorem weight_ones (n : Nat) : weight (List.replicate n 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, weight, ih, Nat.add_comm]

theorem sub_doubles (a : Nat) (ha : 0 < a) : weight (sub a) = 2*a := by
  simp [sub, weight_append, weight_ones, weight]
  omega

def iterate : Nat → List Nat
  | 0 => [1,2]
  | n+1 => (iterate n).flatMap sub

theorem sub_positive (a b : Nat) (hb : b ∈ sub a) : b > 0 := by
  simp [sub] at hb
  omega

theorem iterate_positive (n a : Nat) (ha : a ∈ iterate n) : a > 0 := by
  cases n with
  | zero => simp [iterate] at ha; omega
  | succ n =>
    simp only [iterate, List.mem_flatMap] at ha
    obtain ⟨b, _, h⟩ := ha
    exact sub_positive b a h

theorem flatMap_doubles (a : List Nat) (hp : ∀ b ∈ a, 0 < b) :
    weight (a.flatMap sub) = 2 * weight a := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    have hb := hp b (by simp)
    have hbs : ∀ c ∈ bs, 0 < c := by
      intro c hc
      exact hp c (by simp [hc])
    simp [weight, weight_append, sub_doubles b hb, ih hbs, Nat.mul_add]

/-- Total weight of each substitution block. -/
theorem block_weight (n : Nat) : weight (iterate n) = 3*2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, flatMap_doubles _ (iterate_positive n), ih, Nat.pow_succ]
    grind

theorem iterate_last (n : Nat) :
    ∃ as, iterate n = as++[n+2] ∧ ∀ z ∈ as, z<n+2 := by
  induction n with
  | zero =>
    exact ⟨[1], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨as, h, hb⟩ := ih
    refine ⟨as.flatMap sub ++ List.replicate (n+2-1) 1, ?_, ?_⟩
    · rw [iterate, h, List.flatMap_append]
      simp [sub, List.append_assoc]
    · intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.mp hz
        have hw' := hb w hw
        simp [sub] at hzw
        omega
      · have h1 : z=1 := (List.mem_replicate.mp hz).2
        omega

def priorWeight : Nat → Nat
  | 0 => 0
  | r+1 => priorWeight r + weight (iterate r)

theorem prior_closed (r : Nat) : priorWeight r = 3*(2^r-1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [priorWeight, ih, block_weight, Nat.pow_succ]
    have hp : 0 < (2:Nat)^r := Nat.two_pow_pos r
    omega

/-- Conditional on the plateau decomposition proved separately in the paper,
the first hit lies at the first index of the final plateau of block r.
Here as is the prefix of that block before its (r+2)-letter. -/
theorem first_index_in_model (r : Nat) (as : List Nat)
    (h : iterate r = as++[r+2]) :
    3+priorWeight r+weight as = 3*2^(r+1)-(r+1)-1 := by
  rw [prior_closed, Nat.pow_succ]
  have hw := block_weight r
  rw [h, weight_append] at hw
  simp [weight] at hw
  have hp : 0 < (2:Nat)^r := Nat.two_pow_pos r
  omega

#print axioms iterate_last
#print axioms first_index_in_model
#print axioms block_weight
end FirstOccurrence
