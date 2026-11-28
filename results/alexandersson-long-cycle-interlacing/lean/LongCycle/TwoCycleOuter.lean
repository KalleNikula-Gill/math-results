import LongCycle.TwoCyclePeak
import LongCycle.WindowIncrement
import LongCycle.PoleExpansion

noncomputable section
namespace LongCycle.Series

/-- The two sign tests on every outer bracket throughout the two-cycle
range.  The functions are the actual normalized permutation polynomials. -/
theorem two_cycle_outer_signs {n k j : ℕ} (h256 : 256≤n) (lo : 2*k-1≤n) (hi : n≤3*k)
    (hj : 0<j) (hjJ : j<endpointIndex n (12/5)) :
    let z := occupancyCenter n k j
    0 < (-1:ℝ)^j*scaledValue n k (z+2/5) ∧
    0 < (-1:ℝ)^(j+1)*scaledValue n k (z-2/5) ∧
    ∀ s ∈ Set.Icc (z-2/5) (z+2/5), scaledValue n k s=0 →
      0 < (-1:ℝ)^(j+1)*scaledValue (n+1) k s := by
  let z := occupancyCenter n k j
  let I := Set.Icc (z-2/5) (z+2/5)
  have hk : 2≤k := by omega
  have hn : k≤n := by omega
  have hp : 0<n := by omega
  have ss : 0 < endpointCoordinate n (12/5) := by
    unfold endpointCoordinate
    exact div_pos (by exact_mod_cast hp) (endpoint_index_bounds h256 (by norm_num)).1
  have above := occupancy_outer_above_256 hk hn hi h256 hj hjJ
  have cut : (j:ℝ) ≤ 5/12*Real.sqrt n := by
    have h := (Nat.lt_ceil (a:=Real.sqrt n/(12/5))).1 hjJ
    linarith only [h]
  have wmass (u : ℕ) (s : ℝ) : occupancyWeight n k u s = mass n k u s :=
    occupancyWeight_eq _ _ _ hp s
  have run (s : ℝ) (hs : s ∈ I) :
      (occupancyWeight n k (j+1) s ≤ 25/36*occupancyWeight n k j s →
        0 < (-1:ℝ)^j*scaledValue n k s) ∧
      (occupancyWeight n k j s ≤ 25/36*occupancyWeight n k (j+1) s →
        0 < (-1:ℝ)^(j+1)*scaledValue n k s) ∧
      (scaledValue n k s=0 → 0 < (-1:ℝ)^(j+1)*scaledValue (n+1) k s) := by
    have hs0 : 0<s := by have hlow := hs.1; dsimp [z] at hlow; linarith only [ss,above,hlow]
    let w (u : ℕ) := occupancyWeight n k u s
    have HH : HasSum (fun u : ℕ => (-1:ℝ)^u * w u) (scaledValue n k s) := by
      apply (tail_expansion (n:=n) hk hp hs0).congr_fun
      intro u
      simp [w,wmass,mass,mul_assoc]
    have GG : HasSum (fun u : ℕ => (-1:ℝ)^u*w u*((u:ℝ)-j+relativeIncrement n k u))
        (scaledValue (n+1) k s - (j:ℝ)*scaledValue n k s) := by
      simpa only [w,wmass] using shifted_tail hk hn hs0 (j:ℝ)
    have pos (u : ℕ) (hu : 0<u) : 0<w u := by rw [show w u=mass n k u s from wmass u s]; exact mass_pos hk hn hu _
    obtain ⟨left,right⟩ := occupancy_outer_tails_256 hk hn hi h256 hj hjJ hs
    obtain ⟨a,b,d⟩ := one_charge_peak_signs HH GG (fun u => occupancyWeight_nonneg hk hn hi u s)
      (pos j hj) (pos _ (by omega)) left right (increment_two_cycle_window h256 lo hi cut)
    exact ⟨a,b,fun hr => by simpa [hr] using d hr⟩
  have ends := occupancyWeight_bracket_ends_256 hk hn hi hj
  have low : z-2/5 ∈ I := ⟨le_rfl,by linarith⟩
  have high : z+2/5 ∈ I := ⟨by linarith,le_rfl⟩
  exact ⟨(run _ high).1 ends.1,(run _ low).2.1 ends.2,fun s hs => (run s hs).2.2⟩

end LongCycle.Series
