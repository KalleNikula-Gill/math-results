import LongCycle.OccupancyBounds
import LongCycle.PoleExpansion

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

/-- The unweighted positive term after the substitution `x = exp (-s)`. -/
private def rawMass (m u : ℕ) (x : ℝ) := (u : ℝ)^m * x^u

private theorem rawMass_nonneg (m u : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rawMass m u x := by unfold rawMass; positivity

/-- Once the first two colors have been removed, the ratio test is uniform in
the minimum cycle length. -/
private theorem rawMass_first_tail {m : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hr : (3/2 : ℝ)^m * x ≤ 1/32) (v : ℕ) :
    rawMass m (v+2) x ≤ rawMass m 2 x * (1/32 : ℝ)^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hu : ((v+2+1 : ℕ) : ℝ) ≤ (3/2 : ℝ) * ((v+2 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) v]
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (v+2+1) : (0:ℝ) ≤ ↑(v+2+1)) hu m
    rw [mul_pow] at hp
    have step : rawMass m (v+2+1) x ≤ rawMass m (v+2) x * ((3/2:ℝ)^m*x) := by
      unfold rawMass
      rw [pow_succ x]
      calc
        _ ≤ ((3/2:ℝ)^m * ((v+2:ℕ):ℝ)^m) * (x^(v+2)*x) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (pow_nonneg hx _) hx)
        _ = _ := by ring
    calc
      _ = rawMass m (v+2+1) x := by congr 1
      _ ≤ rawMass m (v+2) x * (1/32 : ℝ) :=
        step.trans (mul_le_mul_of_nonneg_left hr (rawMass_nonneg _ _ hx))
      _ ≤ (rawMass m 2 x * (1/32 : ℝ)^v) * (1/32 : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

private theorem one_color {m k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) :
    occupancy m k 1 = 1 := by
  apply le_antisymm (occupancy_upper k hk 1 m)
  simpa using (occupancy_lower (u:=1) hk hm (by decide))

/-- In the first bracket the whole sum past its first two terms is bounded
by an explicit geometric series. The estimate also applies to the next row. -/
theorem two_term_geometric_error {m k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) {s : ℝ} (hs : 0<s)
    (hr : (3/2 : ℝ)^m * Real.exp (-s) ≤ 1/32) :
    |scaledValue m k s - (-(Real.exp (-s)) + (2:ℝ)^m * Real.exp (-s)^2 * occupancy m k 2)|
      ≤ (2:ℝ)^m * Real.exp (-s)^2 / 31 := by
  let x := Real.exp (-s)
  let a := rawMass m 2 x
  let f (u : ℕ) := (-1:ℝ)^u * rawMass m u x * occupancy m k u
  have hx : 0 < x := Real.exp_pos _
  have H : HasSum f (scaledValue m k s) := by
    apply (tail_expansion (n:=m) hk (by omega) hs).congr_fun
    intro u
    dsimp [f,rawMass,x]
    rw [mul_comm (-s) (u:ℝ),Real.exp_nat_mul]
    ring
  have pref : ∑ i ∈ Finset.range 3, f i = -x + a*occupancy m k 2 := by
    simp [f,Finset.sum_range_succ,rawMass,a,one_color hk hm,zero_pow (show m≠0 by omega)]
  have tail := (hasSum_nat_add_iff' 3).mpr H
  rw [pref] at tail
  have geom : HasSum (fun v : ℕ => (a/32) * (1/32:ℝ)^v) (a/31) := by
    convert (hasSum_geometric_of_lt_one (r:=(1/32:ℝ)) (by norm_num) (by norm_num)).mul_left (a/32) using 1
    ring
  have maj (v : ℕ) : |f (v+3)| ≤ (a/32) * (1/32:ℝ)^v := by
    simp only [f,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg (rawMass_nonneg _ _ hx.le),
      abs_of_nonneg (occupancy_nonnegative hk)]
    calc
      _ ≤ rawMass m (v+3) x := mul_le_of_le_one_right (rawMass_nonneg _ _ hx.le) (occupancy_upper k hk _ _)
      _ ≤ a * (1/32:ℝ)^(v+1) := rawMass_first_tail hx.le hr (v+1)
      _ = _ := by rw [pow_succ]; ring
  change |scaledValue m k s - (-x + a*occupancy m k 2)| ≤ a / 31
  exact abs_le.mpr ⟨hasSum_le (fun v => (abs_le.mp (maj v)).1) geom.neg tail,
    hasSum_le (fun v => (abs_le.mp (maj v)).2) tail geom⟩

/-- The center in the logarithmic coordinate of the two dominant colors. -/
def firstOuterCenter (n k : ℕ) := Real.log ((2:ℝ)^n * occupancy n k 2)

private theorem first_ratio {n k : ℕ} (hk : 2≤k) (hn : k≤n) (s : ℝ) :
    (2:ℝ)^n * Real.exp (-s) * occupancy n k 2 = Real.exp (firstOuterCenter n k-s) := by
  have hq := (one_div_pos.mpr (by norm_num : (0:ℝ)<(2:ℕ))).trans_le (occupancy_lower (u:=2) hk hn (by decide))
  rw [show firstOuterCenter n k-s=firstOuterCenter n k+(-s) by ring,Real.exp_add,firstOuterCenter,
    Real.exp_log (mul_pos (by positivity) hq)]
  ring

/-- The first outer bracket, uniformly for every admissible minimum cycle
length. Throughout it the consecutive row difference has positive sign. -/
theorem first_outer_bracket {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hn₀ : 20 ≤ n) :
    let z := firstOuterCenter n k
    scaledValue n k (z+2/5) < 0 ∧ 0 < scaledValue n k (z-2/5) ∧
      ∀ s ∈ Set.Icc (z-2/5) (z+2/5), scaledValue n k s < scaledValue (n+1) k s := by
  let z := firstOuterCenter n k
  change scaledValue n k (z+2/5) < 0 ∧ 0 < scaledValue n k (z-2/5) ∧ _
  let I := Set.Icc (z-2/5) (z+2/5)
  have qlo : 1/2 ≤ occupancy n k 2 := by simpa using occupancy_lower (u:=2) hk hn (by decide)
  have he : Real.exp (2/5) ≤ 5/3 := by
    have hh := Real.add_one_le_exp (-(2/5:ℝ))
    rw [Real.exp_neg] at hh
    have hh' : 3/5 ≤ 1/Real.exp (2/5) := by linarith [one_div (Real.exp (2/5))]
    have := (le_div_iff₀ (Real.exp_pos _)).mp hh'
    linarith
  have he' : (7/5:ℝ) ≤ Real.exp (2/5) := by linarith [Real.add_one_le_exp (2/5:ℝ)]
  have bounds (s : ℝ) (hs : s ∈ I) :
      |scaledValue n k s - (-Real.exp (-s) + (2:ℝ)^n * Real.exp (-s)^2 * occupancy n k 2)| ≤
        (2:ℝ)^n * Real.exp (-s)^2 / 31 ∧
      |scaledValue (n+1) k s - (-Real.exp (-s) + (2:ℝ)^(n+1) * Real.exp (-s)^2 * occupancy (n+1) k 2)| ≤
        (2:ℝ)^(n+1) * Real.exp (-s)^2 / 31 := by
    have hl : z-2/5 ≤ s := hs.1
    have hA : (2:ℝ)^n * Real.exp (-s) * occupancy n k 2 ≤ 5/3 := by
      rw [first_ratio hk hn]
      exact (Real.exp_le_exp.mpr (show z-s ≤ 2/5 by linarith)).trans he
    have hpos := Real.exp_pos (-s)
    have hp : 0 ≤ (2:ℝ)^n * Real.exp (-s) := by positivity
    have ht : (2:ℝ)^n * Real.exp (-s) ≤ 4 := by nlinarith [mul_le_mul_of_nonneg_left qlo hp]
    have lowpow : (4:ℝ) < 2^n :=
      lt_of_lt_of_le (by norm_num : (4:ℝ)<2^20) (pow_le_pow_right₀ (by norm_num) hn₀)
    have hx1 : Real.exp (-s) < 1 := by
      by_contra! bad
      have := mul_le_mul_of_nonneg_left bad (by positivity : (0:ℝ) ≤ 2^n)
      linarith
    have hs₀ : 0 < s := by have := Real.exp_lt_one_iff.mp hx1; linarith
    have hp₀ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hn₀
    have rat : (3/2:ℝ)^n * Real.exp (-s) ≤ 1/64 := by
      have prod := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (3/4)^n)
      rw [←mul_assoc,←mul_pow] at prod
      norm_num at prod hp₀ ⊢
      linarith
    apply And.intro
    · exact two_term_geometric_error hk hn hs₀ (by linarith)
    · apply two_term_geometric_error hk (by omega) hs₀
      rw [pow_succ]
      nlinarith
  have endHi : z+2/5 ∈ I := ⟨by linarith,le_rfl⟩
  have endLo : z-2/5 ∈ I := ⟨le_rfl,by linarith⟩
  constructor
  · let s := z+2/5
    let x := Real.exp (-s)
    have hx : 0<x := Real.exp_pos _
    have hr := first_ratio hk hn s
    change (2:ℝ)^n*x*occupancy n k 2=Real.exp (z-(z+2/5)) at hr
    rw [show z-(z+2/5) = -(2/5) by ring,Real.exp_neg] at hr
    have small : (2:ℝ)^n*x*occupancy n k 2 ≤ 5/7 := by
      rw [hr,←one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith
    have err := (abs_le.mp (bounds s endHi).1).2
    change scaledValue n k s - (-x + 2^n*x^2*occupancy n k 2) ≤ 2^n*x^2/31 at err
    have raw : (0:ℝ) ≤ 2^n*x^2 := by positivity
    change scaledValue n k s < 0
    nlinarith only [err,mul_le_mul_of_nonneg_right small hx.le,
      mul_le_mul_of_nonneg_left qlo raw,hx]
  constructor
  · let s := z-2/5
    let x := Real.exp (-s)
    have hx : 0<x := Real.exp_pos _
    have hr := first_ratio hk hn s
    change (2:ℝ)^n*x*occupancy n k 2=Real.exp (z-(z-2/5)) at hr
    rw [show z-(z-2/5)=2/5 by ring] at hr
    have large : 7/5 ≤ (2:ℝ)^n*x*occupancy n k 2 := by rw [hr]; exact he'
    have err := (abs_le.mp (bounds s endLo).1).1
    change -(2^n*x^2/31) ≤ scaledValue n k s - (-x + 2^n*x^2*occupancy n k 2) at err
    have raw : (0:ℝ) ≤ 2^n*x^2 := by positivity
    change 0 < scaledValue n k s
    nlinarith only [err,mul_le_mul_of_nonneg_right large hx.le,
      mul_le_mul_of_nonneg_left qlo raw,hx]
  · intro s hs
    obtain ⟨a,b⟩ := bounds s hs
    have a' := (abs_le.mp a).2
    have b' := (abs_le.mp b).1
    rw [pow_succ (2:ℝ)] at b'
    have hdelta := monotone_occupancy (n:=n) (u:=2) hk (by omega) (by decide)
    have raw : (0:ℝ) < 2^n*Real.exp (-s)^2 := by positivity
    nlinarith only [a',b',mul_le_mul_of_nonneg_left qlo raw.le,
      mul_le_mul_of_nonneg_left hdelta raw.le,raw]

/-- A root in the open first bracket has the required sign in the next row. -/
theorem first_outer_root {n k : ℕ} (hk : 2≤k) (hn : k≤n) (hn₀ : 20≤n) :
    ∃ s ∈ Set.Ioo (firstOuterCenter n k-2/5) (firstOuterCenter n k+2/5),
      scaledValue n k s = 0 ∧ 0 < scaledValue (n+1) k s := by
  obtain ⟨hi,lo,inc⟩ := first_outer_bracket hk hn hn₀
  have hb : firstOuterCenter n k-2/5 ≤ firstOuterCenter n k+2/5 := by linarith
  obtain ⟨s,hs,hr⟩ := intermediate_value_Ioo' hb (scaled_continuous n k).continuousOn ⟨hi,lo⟩
  exact ⟨s,hs,hr,hr ▸ inc s ⟨hs.1.le,hs.2.le⟩⟩

end LongCycle.Series
