import LongCycle.PowerBrackets
import LongCycle.SharpPeak
import LongCycle.SymmetricMassGrid

noncomputable section
namespace LongCycle.Series

theorem first_transition_mass {k : ℕ} (hk : 2≤k) (u : ℕ) (s : ℝ) :
    mass (2*k-1) k u s = powerWeight (2*k-2) u s := by
  by_cases zero : u=0
  · subst u; simp [mass,powerWeight,zero_pow (show 2*k-1 ≠ 0 by omega),
      zero_pow (show 2*k-2 ≠ 0 by omega)]
  have up : (u:ℝ) ≠ 0 := by exact_mod_cast zero
  rw [mass,occupancy_single_cycle hk (by omega) (by omega) (by omega),powerWeight,
    show 2*k-1=(2*k-2)+1 by omega,pow_succ]
  field_simp

private theorem transition_increment_near_peak {k j : ℕ} (hk : 129≤k)
    (hj : (j:ℝ) ≤ (5/12)*Real.sqrt ((2*k-1:ℕ):ℝ)) (u : ℕ) :
    0≤relativeIncrement (2*k-1) k u ∧
      relativeIncrement (2*k-1) k u ≤ 1/4+abs ((u:ℝ)-j)/16 := by
  by_cases zz : u=0
  · subst u; simp [relativeIncrement]; positivity
  have up : 0<u := by omega
  refine ⟨increment_nonnegative (by omega) (by omega) up,?_⟩
  let x := Real.sqrt (k:ℝ)
  let y := Real.sqrt ((2*k-1:ℕ):ℝ)
  have kbig : (129:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ)<k := by linarith
  have xp : 0<x := Real.sqrt_pos.mpr kp
  have xs : x^2=(k:ℝ) := Real.sq_sqrt kp.le
  have ys : y^2=((2*k-1:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  have tw : ((2*k-1:ℕ):ℝ)=2*(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤2*k)]; push_cast; ring
  have yx : y ≤ (3/2)*x := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [xs,ys,tw,kp]
  have x11 : 11≤x := (Real.le_sqrt (by norm_num) kp.le).mpr (by linarith)
  change (j:ℝ) ≤ (5/12)*y at hj
  have jx : (j:ℝ) ≤ (3/4)*x := by linarith
  have base : (j:ℝ)/k + 2/x ≤ 1/4 := by
    rw [←xs]
    field_simp
    nlinarith only [jx,mul_le_mul_of_nonneg_right x11 xp.le]
  have absu : (u:ℝ) ≤ j+abs ((u:ℝ)-j) := by linarith [le_abs_self ((u:ℝ)-j)]
  have sep := div_le_div_of_nonneg_left (abs_nonneg ((u:ℝ)-j)) (by norm_num : (0:ℝ)<16) (by linarith : (16:ℝ) ≤ k)
  have eq := div_le_div_of_nonneg_right absu kp.le
  rw [add_div] at eq
  have inc := first_transition_increment_le (k:=k) (u:=u) (by omega) up
  change relativeIncrement (2*k-1) k u ≤ (u:ℝ)/k+2/x at inc
  linarith

/-- Both endpoint signs and the stronger consecutive-row inequality throughout
every moving outer bracket at the first two-cycle transition. -/
theorem first_transition_outer {k j : ℕ} (hk : 129≤k) (hj : 0<j)
    (cut : (j:ℝ) ≤ (5/12)*Real.sqrt ((2*k-1:ℕ):ℝ)) :
    let n := 2*k-1
    let z := powerCenter (2*k-2) j
    0 < (-1:ℝ)^j * scaledValue n k (z+2/5) ∧
    0 < (-1:ℝ)^(j+1) * scaledValue n k (z-2/5) ∧
    ∀ s ∈ Set.Icc (z-2/5) (z+2/5),
      0 < (-1:ℝ)^(j+1)*(scaledValue (2*k) k s - (j:ℝ)*scaledValue n k s) := by
  let n := 2*k-1
  let m := 2*k-2
  let z := powerCenter m j
  let I := Set.Icc (z-2/5) (z+2/5)
  have nn : k≤n := by dsimp [n]; omega
  have pass : n+1=2*k := by dsimp [n]; omega
  have nm : m+1=n := by dsimp [m,n]; omega
  have nm' : (m:ℝ)+1=n := by exact_mod_cast nm
  have size : 4*((j:ℝ)+1)^2 ≤ m := powerWeight_cutoff_size (by dsimp [m]; omega) (nm' ▸ cut)
  have above := powerCenter_above_cutoff hj size
  have ep (s : ℝ) (hs : s∈I) :
      (powerWeight m (j+1) s ≤ (5/7)*powerWeight m j s → 0 < (-1:ℝ)^j*scaledValue n k s) ∧
      (powerWeight m j s ≤ (5/7)*powerWeight m (j+1) s → 0 < (-1:ℝ)^(j+1)*scaledValue n k s) ∧
      0 < (-1:ℝ)^(j+1)*(scaledValue (2*k) k s-(j:ℝ)*scaledValue n k s) := by
    have lo : z-2/5≤s := hs.1
    have sp : 0<s := by
      change ((m:ℝ)+1)/((j:ℝ)+1)+2/5 < z at above
      have : (0:ℝ) ≤ ((m:ℝ)+1)/((j:ℝ)+1) := by positivity
      linarith
    have H : HasSum (fun u : ℕ => (-1:ℝ)^u*powerWeight m u s) (scaledValue n k s) := by
      apply (tail_expansion (k:=k) (n:=n) (by omega) (by omega) sp).congr_fun
      intro u
      rw [←first_transition_mass (k:=k) (by omega)]
      change (-1:ℝ)^u * ((u:ℝ)^n*Real.exp (-s*u)*occupancy n k u) = _
      ring
    have G := shifted_tail (n:=n) (k:=k) (by omega) nn sp (j:ℝ)
    rw [pass] at G
    have inc : HasSum (fun u : ℕ => (-1:ℝ)^u*powerWeight m u s*((u:ℝ)-j+relativeIncrement n k u))
        (scaledValue (2*k) k s-(j:ℝ)*scaledValue n k s) :=
      G.congr_fun fun u => by rw [first_transition_mass (k:=k) (by omega) u s]
    have tails := powerWeight_tails hj size hs
    have rat : powerWeight m j s ≤ (5/3)*powerWeight m (j+1) s := by
      have hh := (Real.exp_le_exp.mpr (show s-z≤2/5 by linarith [hs.2])).trans exp_bracket_width.2
      calc
        _ = _ := powerWeight_back m hj s
        _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hh (powerWeight_nonneg m (j+1) s)
    exact sharp_peak_signs H inc (fun u => powerWeight_nonneg _ u s) (powerWeight_pos _ _ hj _)
      (powerWeight_pos _ _ (by omega) _) rat tails.1 tails.2 (transition_increment_near_peak hk cut)
  have lower : z-2/5 ∈ I := ⟨le_rfl,by linarith⟩
  have upper : z+2/5 ∈ I := ⟨by linarith,le_rfl⟩
  have e : Real.exp (-(2/5:ℝ)) ≤ 5/7 := by
    rw [Real.exp_neg,←one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [exp_bracket_width.1])
  refine ⟨(ep _ upper).1 ?_,(ep _ lower).2.1 ?_,fun s hs => (ep s hs).2.2⟩
  · calc
      _ = _ := powerWeight_step m hj (z+2/5)
      _ ≤ _ := by
        rw [show powerCenter m j-(z+2/5)=-(2/5) by dsimp [z]; ring]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left e (powerWeight_nonneg m j _)
  · calc
      _ = _ := powerWeight_back m hj (z-2/5)
      _ ≤ _ := by
        rw [show z-2/5-powerCenter m j=-(2/5) by dsimp [z]; ring]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left e (powerWeight_nonneg m (j+1) _)

/-- The open bracket contains a root of the lower row, and every such root
has the prescribed strict sign in the next row. -/
theorem first_transition_outer_roots {k j : ℕ} (hk : 129≤k) (hj : 0<j)
    (cut : (j:ℝ) ≤ (5/12)*Real.sqrt ((2*k-1:ℕ):ℝ)) :
    let z := powerCenter (2*k-2) j
    (∃ s ∈ Set.Ioo (z-2/5) (z+2/5), scaledValue (2*k-1) k s = 0) ∧
    ∀ s ∈ Set.Icc (z-2/5) (z+2/5), scaledValue (2*k-1) k s = 0 →
      0 < (-1:ℝ)^(j+1)*scaledValue (2*k) k s := by
  obtain ⟨up,down,sgn⟩ := first_transition_outer hk hj cut
  let z := powerCenter (2*k-2) j
  let a := (-1:ℝ)^j
  let f := fun s => a*scaledValue (2*k-1) k s
  have nonzero : a≠0 := by dsimp [a]; positivity
  have fc : Continuous f := continuous_const.mul (scaled_continuous _ _)
  have h₁ : f (z-2/5) < 0 := by
    dsimp [f,a,z]; rw [pow_succ] at down; linarith
  have h₂ : 0 < f (z+2/5) := up
  have h : z-2/5 ≤ z+2/5 := by linarith
  obtain ⟨s,hs,root⟩ := intermediate_value_Ioo h fc.continuousOn ⟨h₁,h₂⟩
  exact ⟨⟨s,hs,(mul_eq_zero.mp root).resolve_left nonzero⟩,
    fun x hx hr => by simpa only [hr,mul_zero,sub_zero] using sgn x hx⟩

/-- The manuscript's integer cutoff automatically supplies all the required
indices, for every permissible constant c. -/
theorem first_transition_outer_range {k j : ℕ} (hk : 129≤k) (hj : 0<j)
    {c : ℝ} (hc : 12/5≤c) (hJ : j<⌈Real.sqrt ((2*k-1:ℕ):ℝ)/c⌉₊) :
    let J := ⌈Real.sqrt ((2*k-1:ℕ):ℝ)/c⌉₊
    let z := powerCenter (2*k-2) j
    ((2*k-1:ℕ):ℝ)/J < z-2/5 ∧
    (∃ s ∈ Set.Ioo (z-2/5) (z+2/5), scaledValue (2*k-1) k s = 0) ∧
    ∀ s ∈ Set.Icc (z-2/5) (z+2/5), scaledValue (2*k-1) k s = 0 →
      0 < (-1:ℝ)^(j+1)*scaledValue (2*k) k s := by
  let J := ⌈Real.sqrt ((2*k-1:ℕ):ℝ)/c⌉₊
  have cp : 0<c := by linarith
  have jj := Nat.lt_ceil.mp hJ
  have hcut : (j:ℝ) ≤ (5/12)*Real.sqrt ((2*k-1:ℕ):ℝ) := by
    have hh := div_le_div_of_nonneg_left (Real.sqrt_nonneg ((2*k-1:ℕ):ℝ)) (by norm_num : (0:ℝ)<12/5) hc
    linarith
  refine ⟨?_,first_transition_outer_roots hk hj hcut⟩
  have nm : ((2*k-2:ℕ):ℝ)+1=(2*k-1:ℕ) := by exact_mod_cast (show 2*k-2+1=2*k-1 by omega)
  have size := powerWeight_cutoff_size (m:=2*k-2) (by omega) (j:=j) (nm ▸ hcut)
  have bb := powerCenter_above_cutoff hj size
  rw [nm] at bb
  have succ : (j:ℝ)+1≤J := by exact_mod_cast (show j+1≤J by exact hJ)
  have hlim := div_le_div_of_nonneg_left (Nat.cast_nonneg (2*k-1) : (0:ℝ)≤(2*k-1:ℕ))
    (by positivity : (0:ℝ)<(j:ℝ)+1) succ
  change ((2*k-1:ℕ):ℝ)/J < powerCenter (2*k-2) j-2/5
  linarith

end LongCycle.Series
