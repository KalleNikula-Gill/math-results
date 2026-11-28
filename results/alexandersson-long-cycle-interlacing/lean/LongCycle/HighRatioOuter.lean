import LongCycle.HighRatioCenters
import LongCycle.CappedOuter
import LongCycle.RawOuter

noncomputable section
namespace LongCycle.Series
open Filter

/-- The outer half for unbounded degree-to-threshold ratios when the cycle
threshold is large compared with the square-root cutoff. The local occupancy
hypothesis is established uniformly by the pointed recurrence. -/
theorem high_ratio_outer {n k : ℕ} (hk : 100000000≤k) (hn : 64*k≤n)
    (moving : Real.sqrt n≤4*(k:ℝ))
    (Q : ∀ u : ℕ, 0<u → (u:ℝ)≤2*Real.sqrt n → 99/100 ≤ (5+8*(u:ℝ)*k/n)*occupancy n k u) :
    OccupancyOuterRange n k (endpointIndex n 3) := by
  let r := Real.sqrt (n:ℝ)
  let J := endpointIndex n 3
  let z := occupancyCenter n k
  have kk : 2≤k := by omega
  have kn : k≤n := by omega
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have big : (62500:ℝ)≤n := by exact_mod_cast (show 62500≤n by omega)
  have rb : 250≤r := (Real.le_sqrt (by norm_num) np.le).mpr (by linarith)
  have rp : 0<r := by linarith
  have r2 : r^2=(n:ℝ) := Real.sq_sqrt np.le
  have small (j : ℕ) (hj : j<J) : (j:ℝ)≤r/3 := (Nat.lt_ceil.mp hj).le
  have curv (j : ℕ) (hj : j<J) : (2*(14/5)+3)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ) :=
    capped_index (α:=27/80) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hj
  have shift (i : ℕ) (hi : 0 < i) (uc : (i:ℝ)+1≤2*r) :
      -(14/5) ≤ z i-powerCenter (n-1) i ∧ z i-powerCenter (n-1) i ≤ 14/5 :=
    abs_le.mp (local_center_shift kk kn Q i hi uc)
  have above (j : ℕ) (hp : 0<j) (hj : j<J) : (n:ℝ)/((j:ℝ)+1)+2/5 < z j := by
    have h := pure_center_margin (by omega : 0<n) hp (by norm_num) (curv j hj)
    have g := (shift j hp (by linarith [small j hj])).1
    linarith only [h,g]
  have signs (j : ℕ) (hp : 0<j) (hj : j<J) :
      0<(-1:ℝ)^j*scaledValue n k (z j+2/5) ∧
      0<(-1:ℝ)^(j+1)*scaledValue n k (z j-2/5) ∧
      ∀ s ∈ Set.Icc (z j-2/5) (z j+2/5), 0<(-1:ℝ)^(j+1)*(scaledValue (n+1) k s-(j:ℝ)*scaledValue n k s) := by
    have cut := small j hj
    have center := shift j hp (by linarith)
    have posz : 2/5<z j := by
      have p : (0:ℝ)≤(n:ℝ)/((j:ℝ)+1) := by positivity
      linarith only [above j hp hj,p]
    apply occupancy_signs_from_bounds kk kn hp posz (high_ratio_increment hk hn moving cut Q)
    intro s hs
    change s ∈ Set.Icc (z j-2/5) (z j+2/5) at hs
    apply occupancy_tails_of_separation kk kn
    · intro u up uj
      have gap := bounded_power_gap up uj.le (by norm_num) (curv j hj)
      have mono := powerCenter_antitone (n-1) (by omega : 0<u+1) (show u+1≤j by omega)
      have ucap : (u:ℝ)+1≤2*r := by
        have le : (u:ℝ)+1 ≤ j := by exact_mod_cast uj
        linarith
      have usc := shift u up ucap
      change s-z u ≤ -(13/5)
      linarith only [gap,mono,usc.1,center.2,hs.2]
    · intro u uj
      by_cases near : (u:ℝ)+1≤2*r
      · have gap := bounded_power_gap hp le_rfl (by norm_num) (curv j hj)
        have mono := powerCenter_antitone (n-1) (by omega : 0<j+1) uj
        have usc := shift u (by omega) near
        change z u-s≤ -(13/5)
        linarith only [gap,mono,usc.2,center.1,hs.1]
      · have far : r≤(u:ℝ) := by linarith
        have farz := far_center_bound kk kn (by omega : 256≤n) moving far
        change z u≤2*r at farz
        have jj : (j:ℝ)+1≤(2/5)*r := by linarith
        have lower : (5/2)*r ≤ (n:ℝ)/((j:ℝ)+1) := by
          apply (le_div_iff₀ (by positivity)).mpr
          nlinarith only [mul_le_mul_of_nonneg_left jj rp.le,r2]
        change z u-s≤ -(13/5)
        linarith only [farz,rb,above j hp hj,lower,hs.1]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hp hj
    have jj : (j:ℝ)+1≤J := by exact_mod_cast (show j+1≤J from hj)
    have adj := div_le_div_of_nonneg_left np.le (by positivity : (0:ℝ)<(j:ℝ)+1) jj
    exact ⟨by change (n:ℝ)/J ≤ z j-2/5; linarith only [adj,above j hp hj],by linarith⟩
  · intro j hp hj
    have old : j<J := by omega
    have g := bounded_power_gap hp le_rfl (by norm_num) (curv j old)
    have a := (shift j hp (by linarith [small j old])).1
    have b := (shift (j+1) (by omega) (by linarith [small (j+1) hj])).2
    change z (j+1)+2/5≤z j-2/5
    linarith only [g,a,b]
  · intro j hp hj
    obtain ⟨a,b,_⟩ := signs j hp hj
    have both := mul_pos b a
    rw [mul_mul_mul_comm,←pow_add,show j+1+j=1+2*j by omega,pow_add,pow_mul] at both
    norm_num at both
    exact both
  · intro j hp hj s hs hz
    have inc := (signs j hp hj).2.2 s ⟨hs.1.le,hs.2.le⟩
    simpa only [hz,mul_zero,sub_zero] using inc

theorem moving_high_ratio_outer :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 64*k≤n → Real.sqrt n≤4*(k:ℝ) →
      OccupancyOuterRange n k (endpointIndex n 3) := by
  filter_upwards [moving_conditional_occupancy,eventually_ge_atTop ((4*100000000)^2)] with n q big
  intro k hn moving
  have sq : (4*(100000000:ℝ))^2≤n := by exact_mod_cast big
  have rt := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr sq
  have hk : 100000000≤k := by exact_mod_cast (show (100000000:ℝ)≤k by linarith)
  exact high_ratio_outer hk hn moving (fun u hu hc => q k u (by omega) (by omega) hu hc)

/-- Uniform outer control across the full high-ratio regime n≥64k; the two
alternatives specify the raw or the actual weighted crossing centers. -/
theorem outer_range_at_least_64 :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2≤k → 64*k≤n →
      RawOuterRange n k (endpointIndex n 3) ∨ OccupancyOuterRange n k (endpointIndex n 3) := by
  filter_upwards [moving_raw_outer_range,moving_high_ratio_outer] with n raw weighted
  intro k hk hn
  by_cases sm : (k:ℝ)≤Real.sqrt n/4
  · exact Or.inl (raw k hk (by omega) sm 3 (by norm_num))
  · exact Or.inr (weighted k hn (by linarith))

/-- Together the two cutoffs cover every minimum cycle threshold and every
sufficiently large degree at or beyond the first two-cycle transition. -/
theorem eventually_all_outer_ranges :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2≤k → 2*k-1≤n →
      (n≤64*k → OccupancyOuterRange n k (endpointIndex n (7/2))) ∧
      (64*k≤n → RawOuterRange n k (endpointIndex n 3) ∨ OccupancyOuterRange n k (endpointIndex n 3)) := by
  filter_upwards [outer_range_at_least_64,eventually_ge_atTop (64*32768)] with n hi large
  intro k hk lo
  exact ⟨fun bound => bounded_cycle_outer_64 (by omega) lo bound le_rfl,hi k hk⟩

end LongCycle.Series
