import Mathlib

namespace CubeSum

theorem cubicJensen (m : ℕ) (hm : 0 < m) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i)^3 / (m:ℝ)^2 ≤ ∑ i, (f i)^3 := by
  let y : ℝ := ∑ i, f i
  let a : ℝ := y / m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hy : 0 ≤ y := Finset.sum_nonneg (fun i _ => hf i)
  have ha : 0 ≤ a := div_nonneg hy hm'.le
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) (_ : i ∈ Finset.univ) => (show
      3*a^2*f i-2*a^3 ≤ (f i)^3 by
    nlinarith [mul_nonneg (sq_nonneg (f i - a)) (show 0 ≤ f i+2*a by linarith [hf i])]))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have heq : 3*a^2*y - (m:ℝ)*(2*a^3) = y^3 / (m:ℝ)^2 := by
    dsimp [a]
    field_simp
    ring
  rw [show (∑ i, f i) = y from rfl, heq] at h
  exact h

noncomputable def F (m x y : ℝ) : ℝ := (x+y)^2-y^3/m^2-x^3

/-- The relaxed boundary tangent is a global upper barrier in the
other entries' sum, subject to the explicit boundary identities. -/
theorem relaxedBarrier (m T Y y : ℝ) (hm : 0 < m) (hy : 0 ≤ y)
    (hY : m^2 ≤ 2*Y) (hF : F m T Y=0)
    (htan : 2*(T+Y)*m^2 = 3*Y^2) :
    F m T y ≤ 0 := by
  have hiden : (F m T y - F m T Y)*m^2 =
      (2*(T+Y)*m^2 - 3*Y^2)*(y-Y) -
      (y-Y)^2*(y+2*Y-m^2) := by
    unfold F
    field_simp
    ring
  rw [hF, sub_zero, sub_eq_zero.mpr htan, zero_mul, zero_sub] at hiden
  have hr : 0 ≤ (y-Y)^2*(y+2*Y-m^2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hl : F m T y*m^2 ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_left hl (by positivity)

/-- For x>T, within the paper's sum bound, the relaxed deficit is strictly
smaller at x than at the boundary T. -/
theorem strictPastBarrier (m T x y N : ℝ) (ht : 0 < T)
    (h : T < x) (hS : x+y ≤ N) (hlarge : 2*N < 3*T^2) :
    F m x y < F m T y := by
  have hiden : F m x y-F m T y = (x-T)*(x+T+2*y-(x^2+x*T+T^2)) := by
    unfold F
    ring
  have hxx : 0 ≤ x^2-T^2 := by nlinarith [mul_nonneg (show 0 ≤ x-T by linarith) (show 0 ≤ x+T by linarith)]
  have hxt : 0 ≤ x*T-T^2 := by nlinarith [mul_nonneg (show 0 ≤ x-T by linarith) ht.le]
  have hn : x+T+2*y-(x^2+x*T+T^2) < 0 := by linarith
  have hneg := mul_neg_of_pos_of_neg (show 0 < x-T by linarith) hn
  linarith

/-- Exact maximum upper bound at every member of the paper's infinite family. -/
theorem exactFamilyUpper (m : ℕ) (hm : 0 < m) (b : ℝ) (hb : 2 ≤ b)
    (hmb : (m:ℝ) = 2*b^3-3*b) (x : ℝ) (hx : 0 ≤ x)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i)
    (heq : (x + ∑ i, f i)^2 = x^3 + ∑ i, (f i)^3) :
    x ≤ (4/3)*b^2*(b^2-1) := by
  let a : ℝ := (4/3)*b*(b^2-1)
  let T : ℝ := b*a
  let Y : ℝ := m*a
  let y : ℝ := ∑ i, f i
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hy : 0 ≤ y := Finset.sum_nonneg (fun i _ => hf i)
  have hSnonneg : 0 ≤ x+y := add_nonneg hx hy
  have hS : x+y ≤ ((m:ℝ)+1)^2 := by
    let g : Fin (m+1) → ℝ := Fin.cases x f
    have hg : ∀ i, 0 ≤ g i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [g] using hx
      · simpa [g] using hf j
    have hcup := cubicJensen (m+1) (by omega) g hg
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hcup
    simp [g, Nat.cast_add, Nat.cast_one] at hcup
    rw [← heq] at hcup
    have hc : (x+y)^3 ≤ (x+y)^2*((m:ℝ)+1)^2 :=
      (div_le_iff₀ (by positivity)).mp hcup
    rcases eq_or_lt_of_le hSnonneg with hz|hz
    · have hz' : x+y = 0 := hz.symm
      rw [hz']; positivity
    · have hmulp : 0 < (x+y)^2 := by positivity
      refine le_of_not_gt (fun hbad => ?_)
      have hmult := mul_lt_mul_of_pos_left hbad hmulp
      nlinarith [hmult]
  have h2b : 4 ≤ b^2 := by nlinarith
  have hT : b^4 ≤ T := by
    have ht : T - b^4 = (b^2*(b^2-4))/3 := by dsimp [T,a]; ring
    nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ b^2-4 by linarith)]
  have hpT : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hT2 : b^8 ≤ T^2 := by nlinarith [mul_nonneg (show 0 ≤ T-b^4 by linarith) (show 0 ≤ T+b^4 by positivity)]
  have hN : (m:ℝ)+1 ≤ 2*b^3 := by linarith
  have hN2 : ((m:ℝ)+1)^2 ≤ 4*b^6 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*b^3-((m:ℝ)+1) by linarith)
      (show 0 ≤ 2*b^3+((m:ℝ)+1) by positivity)]
  have hlarge : 2*((m:ℝ)+1)^2 < 3*T^2 := by
    nlinarith [mul_nonneg (show 0 ≤ b^2-4 by linarith) (show 0 ≤ b^6 by positivity),
      show 0 < b^6 by positivity]
  have hJ := cubicJensen m hm f hf
  have hnon : 0 ≤ F m x y := by dsimp [F,y]; linarith
  have hY : (m:ℝ)^2 ≤ 2*Y := by
    have ha : a = (2/3)*((m:ℝ)+b) := by rw [hmb]; dsimp [a]; ring
    dsimp [Y]
    rw [ha]
    nlinarith [mul_nonneg hm'.le (show 0 ≤ b by linarith)]
  have htan : 2*(T+Y)*(m:ℝ)^2 = 3*Y^2 := by dsimp [T,Y,a]; rw [hmb]; ring
  have hzero : F m T Y = 0 := by
    have hcancel : Y^3/(m:ℝ)^2 = (m:ℝ)*a^3 := by dsimp [Y]; field_simp
    unfold F
    rw [hcancel]
    dsimp [T,Y,a]
    rw [hmb]
    ring
  have hbarrier := relaxedBarrier m T Y y hm' hy hY hzero htan
  have hfinal : x ≤ T := by
    refine le_of_not_gt (fun hbad => ?_)
    have hstrict := strictPastBarrier m T x y (((m:ℝ)+1)^2) hpT hbad hS hlarge
    linarith
  unfold T a at hfinal
  nlinarith

#print axioms exactFamilyUpper
#print axioms cubicJensen
#print axioms relaxedBarrier
#print axioms strictPastBarrier
end CubeSum
