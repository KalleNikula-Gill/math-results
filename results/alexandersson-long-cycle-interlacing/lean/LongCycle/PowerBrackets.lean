import LongCycle.PoleExpansion

noncomputable section
namespace LongCycle.Series

/-- Center of neighboring terms of a pure power-weighted exponential sum. -/
def powerCenter (m j : ℕ) := (m:ℝ)*Real.log (((j:ℝ)+1)/j)

def powerWeight (m u : ℕ) (s : ℝ) := (u:ℝ)^m*Real.exp (-s*u)

theorem powerWeight_nonneg (m u : ℕ) (s : ℝ) : 0≤powerWeight m u s := by
  unfold powerWeight; positivity

theorem powerWeight_pos (m u : ℕ) (hu : 0<u) (s : ℝ) : 0<powerWeight m u s := by
  unfold powerWeight; positivity

theorem powerWeight_step (m : ℕ) {u : ℕ} (hu : 0<u) (s : ℝ) :
    powerWeight m (u+1) s = powerWeight m u s * Real.exp (powerCenter m u-s) := by
  have up : (0:ℝ)<u := by exact_mod_cast hu
  simp only [powerWeight,powerCenter,Nat.cast_add,Nat.cast_one,Real.exp_sub,Real.exp_nat_mul,
    Real.exp_log (show 0 < ((u:ℝ)+1)/u by positivity),div_pow]
  rw [show -s*((u:ℝ)+1)=(-s*(u:ℝ))+(-s) by ring,Real.exp_add,Real.exp_neg s]
  field_simp [up.ne']

theorem powerWeight_back (m : ℕ) {u : ℕ} (hu : 0<u) (s : ℝ) :
    powerWeight m u s = powerWeight m (u+1) s * Real.exp (s-powerCenter m u) := by
  rw [powerWeight_step m hu s,mul_assoc,←Real.exp_add]
  simp

theorem powerCenter_antitone (m : ℕ) {j u : ℕ} (hj : 0<j) (hu : j≤u) :
    powerCenter m u ≤ powerCenter m j := by
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have up : (0:ℝ)<u := by exact_mod_cast (hj.trans_le hu)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ up jp).mpr
  have hh : (j:ℝ)≤u := by exact_mod_cast hu
  nlinarith

theorem powerCenter_gap (m : ℕ) {j : ℕ} (hj : 0<j) :
    (m:ℝ)/((j:ℝ)+1)^2 ≤ powerCenter m j-powerCenter m (j+1) := by
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have sp : (0:ℝ)<(j:ℝ)+1 := by positivity
  have a : 0<((j:ℝ)+1)/j := by positivity
  have b : 0<((j:ℝ)+1+1)/(j+1) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at h
  have iden : (((j:ℝ)+1+1)/(j+1))/(((j:ℝ)+1)/j) - 1 = -(1/((j:ℝ)+1)^2) := by
    field_simp; ring
  rw [iden] at h
  simp only [powerCenter,Nat.cast_add,Nat.cast_one]
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  rw [mul_sub,mul_neg,mul_one_div] at hh
  linarith

/-- The innermost outer bracket lies strictly above the middle cutoff. -/
theorem powerCenter_above_cutoff {m j : ℕ} (hj : 0<j) (size : 4*((j:ℝ)+1)^2 ≤ m) :
    ((m:ℝ)+1)/((j:ℝ)+1) + 2/5 < powerCenter m j := by
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have hh := Real.le_log_one_add_of_nonneg (one_div_nonneg.mpr jp.le)
  rw [show 1+1/(j:ℝ)=((j:ℝ)+1)/j by field_simp] at hh
  have nn : 2*(1/(j:ℝ))/(1/j+2)=2/(2*(j:ℝ)+1) := by
    field_simp; ring
  rw [nn] at hh
  calc
    _ < (m:ℝ) * (2/(2*(j:ℝ)+1)) := by
      have h₁ : 0<(j:ℝ)+1 := by positivity
      have h₂ : 0<2*(j:ℝ)+1 := by positivity
      field_simp
      nlinarith only [size,jp,sq_nonneg (j:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)

private theorem exp_small : Real.exp (-(18/5:ℝ)) ≤ 1/24 := by
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (1+9/80))
    (show (1:ℝ)+9/80≤Real.exp (9/80) by linarith [Real.add_one_le_exp (9/80:ℝ)]) 32
  rw [←Real.exp_nat_mul] at hh
  norm_num at hh
  rw [Real.exp_neg,←one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem exp_bracket_width : 7/5 ≤ Real.exp (2/5) ∧ Real.exp (2/5) ≤ 5/3 := by
  constructor
  · linarith [Real.add_one_le_exp (2/5:ℝ)]
  · have h := Real.add_one_le_exp (-(2/5:ℝ))
    rw [Real.exp_neg] at h
    have hh : 3/5≤1/Real.exp (2/5) := by linarith [one_div (Real.exp (2/5))]
    have := (le_div_iff₀ (Real.exp_pos _)).mp hh
    linarith

/-- In every indicated bracket both complete tails of the pure weights have
successive ratios at most 1/24, uniformly in the index. -/
theorem powerWeight_tails {m j : ℕ} (hj : 0<j) (size : 4*((j:ℝ)+1)^2 ≤ m)
    {s : ℝ} (hs : s ∈ Set.Icc (powerCenter m j-2/5) (powerCenter m j+2/5)) :
    (∀ i<j, powerWeight m (j-1-i) s ≤ powerWeight m j s/24*(1/24:ℝ)^i) ∧
    (∀ i : ℕ, powerWeight m (i+(j+2)) s ≤ powerWeight m (j+1) s/24*(1/24:ℝ)^i) := by
  have posm : 0<m := by
    have h : 0<4*((j:ℝ)+1)^2 := by positivity
    exact_mod_cast (h.trans_le size)
  have gap (u : ℕ) (hu : 0<u) (old : u≤j) : 4 ≤ powerCenter m u-powerCenter m (u+1) := by
    have ule : (u:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast (Nat.add_le_add_right old 1)
    have sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr ule
    exact ((le_div_iff₀ (by positivity : (0:ℝ)<((u:ℝ)+1)^2)).mpr (by linarith)).trans (powerCenter_gap m hu)
  have stepL (u : ℕ) (hu : u<j) : powerWeight m u s ≤ powerWeight m (u+1) s*(1/24) := by
    by_cases z : u=0
    · subst u
      simpa [powerWeight,zero_pow posm.ne'] using
        (mul_nonneg (powerWeight_nonneg m 1 s) (by norm_num : (0:ℝ)≤1/24))
    have sep := (gap u (by omega) hu.le)
    have mono := powerCenter_antitone m (by omega : 0<u+1) (show u+1≤j by omega)
    have w := hs.2
    have dist : s-powerCenter m u ≤ -(18/5:ℝ) := by linarith
    calc
      _ = _ := powerWeight_back m (by omega : 0<u) s
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr dist).trans exp_small) (powerWeight_nonneg _ _ _)
  have stepR (u : ℕ) (hu : j+1≤u) : powerWeight m (u+1) s ≤ powerWeight m u s*(1/24) := by
    have sep := gap j hj le_rfl
    have mono := powerCenter_antitone m (by omega : 0<j+1) hu
    have w := hs.1
    have dist : powerCenter m u-s ≤ -(18/5:ℝ) := by linarith
    calc
      _ = _ := powerWeight_step m (by omega : 0<u) s
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr dist).trans exp_small) (powerWeight_nonneg _ _ _)
  have left (i : ℕ) (hi : i≤j) :
      powerWeight m (j-i) s ≤ powerWeight m j s*(1/24:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have st := stepL (j-(i+1)) (by omega)
      rw [show j-(i+1)+1=j-i by omega] at st
      exact st.trans (by simpa only [pow_succ,mul_assoc] using
        mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℝ)≤1/24))
  have right (i : ℕ) : powerWeight m (j+1+i) s ≤ powerWeight m (j+1) s*(1/24:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have tt := mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/24)
      exact (stepR (j+1+i) (by omega)).trans (by simpa only [pow_succ,mul_assoc] using tt)
  constructor
  · intro i hi
    have h := left (i+1) (by omega)
    rw [show j-(i+1)=j-1-i by omega,pow_succ] at h
    linarith
  · intro i
    have h := right (i+1)
    rw [show j+1+(i+1)=i+(j+2) by omega,pow_succ] at h
    linarith

/-- Every moving index below the manuscript's cutoff satisfies the separation
hypothesis. This bound includes its smallest allowed cutoff constant 12/5. -/
theorem powerWeight_cutoff_size {m j : ℕ} (hm : 256≤m)
    (hj : (j:ℝ) ≤ (5/12)*Real.sqrt ((m:ℝ)+1)) : 4*((j:ℝ)+1)^2 ≤ m := by
  let r := Real.sqrt ((m:ℝ)+1)
  have h₀ : (0:ℝ)≤(m:ℝ)+1 := by positivity
  have sq : r^2=(m:ℝ)+1 := Real.sq_sqrt h₀
  have r16 : 16≤r := (Real.le_sqrt (by norm_num) h₀).mpr (by exact_mod_cast (show 16^2≤m+1 by omega))
  have hA : (j:ℝ)+1 ≤ (23/48)*r := by change (j:ℝ)≤5/12*r at hj; linarith
  have hsq := (sq_le_sq₀ (by positivity : (0:ℝ)≤(j:ℝ)+1) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mpr hA
  have big : (256:ℝ)≤m := by exact_mod_cast hm
  nlinarith only [hsq,sq,big]

end LongCycle.Series
