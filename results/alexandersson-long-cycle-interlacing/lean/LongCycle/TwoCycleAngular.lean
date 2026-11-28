import LongCycle.TwoCycleComparison
import LongCycle.TwoCycleErrors

noncomputable section
namespace LongCycle.TwoCycle
open Complex

private theorem halfSingle_errors {s : ℝ} (hs : 0≤s) {j : ℕ} (hj : 3≤j) {E F : ℝ}
    (h : PowerSumErrors s j E F) :
    |halfSingle s j-cosRow (principalAngle s) j| ≤ E/2 ∧
    |step (principalAngle s) (halfSingle s) j-negSinRow (principalAngle s) j| ≤ F/2 := by
  let θ := principalAngle s
  have ⟨v,w⟩ := h
  rw [pole_eq_halfSingle hs hj,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at v
  rw [pole_eq_halfSingle hs hj,pole_eq_halfSingle hs (show 3≤j+1 by omega),
    ←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_div,←Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs] at w
  change |2*halfSingle s j-2*cosRow θ j|≤E at v
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at v
  have id : (2*halfSingle s (j+1)-Real.cos θ*(2*halfSingle s j))/Real.sin θ +
      2*Real.sin ((j:ℝ)*θ) = 2*(step θ (halfSingle s) j-negSinRow θ j) := by
    dsimp [step,negSinRow]; ring
  change |(2*halfSingle s (j+1)-Real.cos θ*(2*halfSingle s j))/Real.sin θ +
      2*Real.sin ((j:ℝ)*θ)| ≤ F at w
  rw [id,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at w
  change |halfSingle s j-cosRow θ j|≤E/2 ∧ |step θ (halfSingle s) j-negSinRow θ j|≤F/2
  constructor <;> linarith only [v,w]

/-- Explicit, positive normalizing amplitude of the two-cycle comparison. -/
def amplitude (k n : ℕ) : ℝ := 2*(1+weightSum k (n-2*k))

theorem amplitude_pos (k n : ℕ) : 0 < amplitude k n := by
  have h : 0 ≤ weightSum k (n-2*k) := Finset.sum_nonneg (fun i _ => weight_nonneg ..)
  dsimp [amplitude]
  linarith

/-- Uniform angular sign comparison on the whole open two-cycle sector.
The trigonometric phase is n times the principal pole angle. -/
theorem angular_bounds_precise {k n : ℕ} (hk : 86≤k) (hl : 2*k≤n) (hu : n≤3*k-1)
    {s : ℝ} (hs : 0≤s) (ht : s≤12/5*Real.sqrt n) :
    let H := amplitude k n
    let θ := principalAngle s
    |(n:ℝ)*angularValue n k s/H - Real.cos ((n:ℝ)*θ)| ≤ 17/25 ∧
    |(((n+1:ℕ):ℝ)*angularValue (n+1) k s - Real.cos θ*((n:ℝ)*angularValue n k s))/(H*Real.sin θ) +
      Real.sin ((n:ℝ)*θ)| ≤ 71/100+(if n+1=3*k then 1/200 else 0) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  let θ := principalAngle s
  let n := 2*k+d
  let A := 1+weightSum k d
  let p := halfSingle s
  have Ypos : 0<Real.sin θ := sin_principalAngle_pos s
  have Heq : amplitude k (2*k+d) = 2*A := by simp [A,amplitude]
  have one (j : ℕ) (hj : k≤j) := halfSingle_errors hs (show 3≤j by omega)
    ((two_cycle_power_errors_through_three hk (by omega : 2*k+d≤3*k) hs ht).1 j hj)
  have top := halfSingle_errors hs (show 3≤n by dsimp [n]; omega)
    ((two_cycle_power_errors_through_three hk (by omega : 2*k+d≤3*k) hs ht).2 n (by dsimp [n]; omega))
  have kpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have radius := (two_cycle_radius_through_three hk (by omega : 2*k+d≤3*k) hs ht).2
  have ry : ‖pole s 0‖*Real.sin θ=Real.pi := by
    rw [show θ = (pole s 0).arg from principalAngle_arg hs,Complex.norm_mul_sin_arg]; simp [pole]
  have hscale : 1/((k:ℝ)*Real.sin θ) ≤ 18/125 := by
    rw [show 1/((k:ℝ)*Real.sin θ)=‖pole s 0‖/(Real.pi*k) by
      rw [←ry]
      field_simp [Ypos.ne',kpos.ne',(norm_pos_iff.mpr (pole_ne_zero s 0)).ne']
      ]
    exact radius
  have out := assembled_comparison (d:=d) (by omega : 5≤k) (by omega) (θ:=θ) (p:=p) Ypos hscale
    (fun j hj => by convert (one j hj).1 using 1; norm_num)
    (fun j hj => by convert (one j hj).2 using 1; norm_num)
    (by convert top.1 using 1; norm_num)
    (by convert top.2 using 1; norm_num)
  obtain ⟨v,w⟩ := out
  have low := angular_real_window (by omega : 3≤k) (show d<k by omega) hs

  have high := angular_real_window_through_three (by omega : 3≤k) (show d+1≤k by omega) hs
  change (n:ℝ)*angularValue n k s/2=assembled k d p at low
  change ((n+1:ℕ):ℝ)*angularValue (n+1) k s/2=assembled k (d+1) p + cubic k (d+1) p at high
  have ha : 1≤A := by
    have : 0≤weightSum k d := Finset.sum_nonneg (fun i _ => weight_nonneg k d i)
    dsimp [A]; linarith
  have pb : |p k| ≤ 28/25 := by
    have e := (one k le_rfl).1
    have c : |cosRow θ k|≤1 := Real.abs_cos_le_one _
    calc
      _ = |(p k-cosRow θ k)+cosRow θ k| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (by change |p k-cosRow θ k|≤_ at e
                                         linarith only [e,c])
  have extra_bound :
      |cubic k (d+1) p/(A*Real.sin θ)| ≤ (if n+1=3*k then 1/200 else 0) := by
    by_cases edge : d+1=k
    · rw [if_pos (show n+1=3*k by dsimp [n]; omega),cubic,if_pos edge,abs_div,abs_div,abs_mul,abs_pow,
        abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (sq_pos_of_pos kpos),abs_of_pos (mul_pos (by linarith) Ypos)]
      have inv : 1/(k:ℝ) ≤ 1/86 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
      have b₁ : 1/A ≤ 1 := (div_le_one (by linarith)).2 ha
      calc
        _ = 2*|p k|^3*(1/A)*(1/((k:ℝ)*Real.sin θ))*(1/(k:ℝ)) := by ring_nf
        _ ≤ 2*(28/25:ℝ)^3*1*(18/125)*(1/86) := by gcongr
        _ ≤ 1/200 := by norm_num
    · simp [cubic,edge,show n+1≠3*k by dsimp [n]; omega]
  have eqV : (n:ℝ)*angularValue n k s/(2*A) = assembled k d p/A := by rw [←low]; ring_nf
  have eqW : (((n+1:ℕ):ℝ)*angularValue (n+1) k s-
      Real.cos θ*((n:ℝ)*angularValue n k s))/(2*A*Real.sin θ) + Real.sin ((n:ℝ)*θ) =
        (step θ (fun a => assembled k a p) d/A-negSinRow θ n)+cubic k (d+1) p/(A*Real.sin θ) := by
    calc
      _ = (((n+1:ℕ):ℝ)*angularValue (n+1) k s/2-
          Real.cos θ*((n:ℝ)*angularValue n k s/2))/(A*Real.sin θ)+Real.sin ((n:ℝ)*θ) := by ring_nf
      _ = _ := by rw [high,low]; dsimp only [step,negSinRow]; ring_nf
  dsimp only
  rw [Heq]
  change |(n:ℝ)*angularValue n k s/(2*A)-Real.cos ((n:ℝ)*θ)|≤17/25 ∧
    |(((n+1:ℕ):ℝ)*angularValue (n+1) k s-Real.cos θ*((n:ℝ)*angularValue n k s))/(2*A*Real.sin θ) +
      Real.sin ((n:ℝ)*θ)| ≤ 71/100+(if n+1=3*k then 1/200 else 0)
  rw [eqV,eqW]
  exact ⟨v,(abs_add_le ..).trans (add_le_add w extra_bound)⟩

theorem angular_bounds {k n : ℕ} (hk : 86≤k) (hl : 2*k≤n) (hu : n≤3*k-2)
    {s : ℝ} (hs : 0≤s) (ht : s≤12/5*Real.sqrt n) :
    let H := amplitude k n
    let θ := principalAngle s
    |(n:ℝ)*angularValue n k s/H - Real.cos ((n:ℝ)*θ)| ≤ 17/25 ∧
    |(((n+1:ℕ):ℝ)*angularValue (n+1) k s - Real.cos θ*((n:ℝ)*angularValue n k s))/(H*Real.sin θ) +
      Real.sin ((n:ℝ)*θ)| ≤ 71/100 := by
  simpa only [if_neg (show n+1≠3*k by omega),add_zero] using
    angular_bounds_precise hk hl (by omega : n≤3*k-1) hs ht

theorem angular_bounds_through_three {k n : ℕ} (hk : 86≤k) (hl : 2*k≤n) (hu : n≤3*k-1)
    {s : ℝ} (hs : 0≤s) (ht : s≤12/5*Real.sqrt n) :
    let H := amplitude k n
    let θ := principalAngle s
    |(n:ℝ)*angularValue n k s/H - Real.cos ((n:ℝ)*θ)| ≤ 17/25 ∧
    |(((n+1:ℕ):ℝ)*angularValue (n+1) k s - Real.cos θ*((n:ℝ)*angularValue n k s))/(H*Real.sin θ) +
      Real.sin ((n:ℝ)*θ)| ≤ 18/25 := by
  have ⟨v,w⟩ := angular_bounds_precise hk hl hu hs ht
  refine ⟨v,w.trans ?_⟩
  split <;> norm_num

end LongCycle.TwoCycle

