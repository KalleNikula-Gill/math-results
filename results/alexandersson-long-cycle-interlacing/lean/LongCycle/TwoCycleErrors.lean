import LongCycle.TwoCycleEnvelope

noncomputable section
namespace LongCycle
open Complex
open scoped BigOperators

theorem tsum_secondary_comparison {F : ℤ → ℂ} {g : ℕ → ℝ} (sg : Summable g)
    (major : ∀ j : ℕ, ‖F (((j+1:ℕ):ℤ)+1)‖ ≤ g j ∧ ‖F (-((j+1:ℕ):ℤ))‖ ≤ g j) :
    Summable F ∧ ‖(∑' d, F d) - (F 0+F 1)‖ ≤ 2*∑' j, g j := by
  let A (i : ℕ) := F ((i:ℤ)+1)
  let B (i : ℕ) := F (-((i:ℤ)+1))
  have ma (i : ℕ) : ‖A (i+1)‖ ≤ g i := (major i).1
  have mb (i : ℕ) : ‖B i‖ ≤ g i := by simpa [B] using (major i).2
  have sa0 := Summable.of_norm_bounded sg ma
  have sb := Summable.of_norm_bounded sg mb
  have sa : Summable A := (summable_nat_add_iff 1).mp sa0
  have whole := sa.hasSum.of_add_one_of_neg_add_one sb.hasSum
  refine ⟨whole.summable,?_⟩
  rw [whole.tsum_eq,sa.tsum_eq_zero_add,show A 0 = F 1 by simp [A]]
  have h := (norm_add_le (∑' i, A (i+1)) (∑' i, B i)).trans
    (add_le_add (tsum_of_norm_bounded sg.hasSum ma) (tsum_of_norm_bounded sg.hasSum mb))
  convert h using 1 <;> ring_nf

/-- Errors of the real cosine approximation and the centered sine
approximation, expressed in the complex norm for the actual pole power sum. -/
def PowerSumErrors (s : ℝ) (m : ℕ) (E F : ℝ) : Prop :=
  let θ := principalAngle s
  ‖polePowerSum s m - (2*Real.cos ((m:ℝ)*θ):ℝ)‖ ≤ E ∧
  ‖(polePowerSum s (m+1)-(Real.cos θ:ℂ)*polePowerSum s m)/(Real.sin θ:ℂ) +
    (2*Real.sin ((m:ℝ)*θ):ℝ)‖ ≤ F

private theorem power_errors_of_majorant {s : ℝ} (hs : 0≤s) {m : ℕ} {L : ℝ} (hL : 0≤L)
    (hb : ∀ (j : ℕ) (d : ℤ), d=((j+1:ℕ):ℤ)+1 ∨ d = -((j+1:ℕ):ℤ) →
      ‖poleMultiplier s d‖^m ≤ L*secondaryMajorant j) :
    PowerSumErrors s m (2*L*(3/25)) (2*L*(37/100)) := by
  let u := poleMultiplier s
  let θ := principalAngle s
  let c := Real.cos θ
  let y := Real.sin θ
  let F (d : ℤ) := u d^m*(u d-(c:ℂ))
  have yp : 0<y := sin_principalAngle_pos s
  obtain ⟨⟨se,be⟩,⟨sf,bf⟩⟩ := two_cycle_majorant_sums
  have bounds (j : ℕ) (d : ℤ) (hd : d=((j+1:ℕ):ℤ)+1 ∨ d = -((j+1:ℕ):ℤ)) :
      ‖u d ^m‖ ≤ L*secondaryMajorant j ∧
      ‖u d ^(m+1)‖ ≤ L*secondaryMajorant j ∧
      ‖F d‖ ≤ (y*L)*weightedSecondaryMajorant j := by
    have mag := hb j d hd
    have arg := poleMultiplier_angle_bound hs d
    have fr : |1-2*(d:ℝ)| = 2*((j:ℝ)+1)+1 := by
      rcases hd with rfl|rfl
      · push_cast
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) j])]
        ring
      · push_cast
        rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])]
        ring
    rw [fr] at arg
    rw [norm_pow,norm_pow]
    refine ⟨mag,(pow_le_pow_of_le_one (norm_nonneg _) (transition_unit_norm s d)
      (Nat.le_succ m)).trans mag,?_⟩
    dsimp only [F]
    rw [norm_mul,norm_pow]
    apply (mul_le_mul mag arg (norm_nonneg _) (mul_nonneg hL (secondaryMajorant_pos _).le)).trans
    dsimp [weightedSecondaryMajorant,θ,y]
    ring_nf
    exact le_rfl
  have b0 := tsum_secondary_comparison (F:=fun d => u d^m) (se.mul_left L)
    (fun j => ⟨(bounds j _ (Or.inl rfl)).1,(bounds j _ (Or.inr rfl)).1⟩)
  have b1 := tsum_secondary_comparison (F:=fun d => u d^(m+1)) (se.mul_left L)
    (fun j => ⟨(bounds j _ (Or.inl rfl)).2.1,(bounds j _ (Or.inr rfl)).2.1⟩)
  have b2 := tsum_secondary_comparison (F:=F) (sf.mul_left (y*L))
    (fun j => ⟨(bounds j _ (Or.inl rfl)).2.2,(bounds j _ (Or.inr rfl)).2.2⟩)
  have b0' := b0.2
  have b2' := b2.2
  rw [tsum_mul_left] at b0' b2'
  have fs : (∑' d, F d) = polePowerSum s (m+1) - (c:ℂ)*polePowerSum s m := by
    change _ = (∑' d, u d ^ (m+1))-(c:ℂ)*∑' d, u d ^ m
    rw [←tsum_mul_left,←b1.1.tsum_sub (b0.1.mul_left (c:ℂ))]
    apply tsum_congr
    intro d
    dsimp only [F]
    ring
  have fp : F 0+F 1 = (-2*y*Real.sin ((m:ℝ)*θ) : ℝ) := by
    have eq : F 0+F 1 =
        (u 0^(m+1)+u 1^(m+1))-(c:ℂ)*(u 0^m+u 1^m) := by dsimp only [F]; ring
    rw [eq, show u 0^(m+1)+u 1^(m+1) = _ from principal_power_pair hs _,
      show u 0^m+u 1^m = _ from principal_power_pair hs _]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.cos_add]
    dsimp [θ,c,y]
    push_cast
    ring
  rw [fs,fp] at b2'
  constructor
  · rw [←principal_power_pair hs]
    apply b0'.trans
    nlinarith only [mul_le_mul_of_nonneg_left be hL]
  · change ‖(polePowerSum s (m+1)-(c:ℂ)*polePowerSum s m)/(y:ℂ) +
        (2*Real.sin ((m:ℝ)*θ):ℝ)‖ ≤ _
    have yc : (y:ℂ) ≠ 0 := by exact_mod_cast yp.ne'
    rw [show (polePowerSum s (m+1)-(c:ℂ)*polePowerSum s m)/(y:ℂ) +
        (2*Real.sin ((m:ℝ)*θ):ℝ) =
        (polePowerSum s (m+1)-(c:ℂ)*polePowerSum s m-(-2*y*Real.sin ((m:ℝ)*θ):ℝ))/(y:ℂ) by
        push_cast; field_simp; ring]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp,div_le_iff₀ yp]
    apply b2'.trans
    nlinarith only [mul_le_mul_of_nonneg_left bf (mul_nonneg yp.le hL)]

/-- All four uniform error estimates used in the two-cycle strip. At
degree at least 2k, splitting off another k powers gains the factor 3/25. -/
theorem two_cycle_power_errors_through_three {n k : ℕ} (hk : 86 ≤ k) (hn : n ≤ 3*k)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 12/5*Real.sqrt n) :
    (∀ m, k ≤ m → PowerSumErrors s m (6/25) (37/50)) ∧
    (∀ m, 2*k ≤ m → PowerSumErrors s m (18/625) (111/1250)) := by
  have hr := (two_cycle_radius_through_three hk hn hs ht).1
  have bounds (j : ℕ) (d : ℤ) (hd : d=((j+1:ℕ):ℤ)+1 ∨ d = -((j+1:ℕ):ℤ)) :
      ‖poleMultiplier s d‖^k ≤ secondaryMajorant j := by
    have h := two_cycle_secondary_majorant hk hr j
    rcases hd with rfl|rfl
    · exact h
    · rwa [transition_norm_symm]
  have mono (d : ℤ) {a b : ℕ} (ab : a≤b) :=
    pow_le_pow_of_le_one (norm_nonneg (poleMultiplier s d)) (transition_unit_norm s d) ab
  constructor
  · intro m hm
    convert power_errors_of_majorant hs (m:=m) (L:=1) (by norm_num) (fun j d hd =>
      (mono d hm).trans (by simpa using bounds j d hd)) using 1 <;> norm_num
  · intro m hm
    convert power_errors_of_majorant hs (m:=m) (L:=3/25) (by norm_num) (fun j d hd => ?_) using 1 <;> try norm_num
    have h := bounds j d hd
    have upper := (two_cycle_majorant_sums.1.1.le_tsum j (fun a ha => (secondaryMajorant_pos a).le)).trans
      two_cycle_majorant_sums.1.2
    apply (mono d hm).trans
    rw [two_mul,pow_add]
    exact mul_le_mul (h.trans upper) h (pow_nonneg (norm_nonneg _) _) (by norm_num)

theorem two_cycle_power_errors {n k : ℕ} (hk : 86 ≤ k) (hn : n ≤ 3*k-2)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 12/5*Real.sqrt n) :
    (∀ m, k ≤ m → PowerSumErrors s m (6/25) (37/50)) ∧
    (∀ m, 2*k ≤ m → PowerSumErrors s m (18/625) (111/1250)) :=
  two_cycle_power_errors_through_three hk (by omega) hs ht

end LongCycle
