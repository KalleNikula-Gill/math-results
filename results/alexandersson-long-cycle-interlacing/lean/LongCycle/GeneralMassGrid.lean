import LongCycle.OccupancyRatio
import LongCycle.MovingIncrement

noncomputable section
namespace LongCycle.Series
open Polynomial
open scoped BigOperators

private theorem binMass_derivative {n j : ℕ} (hj : 0<j) (hn : j<n) (x : ℝ) :
    HasDerivAt (binMass n j)
      ((n.choose j:ℝ)*x^(j-1)*(1-x)^(n-j-1)*((j:ℝ)-n*x)) x := by
  have h := (((hasDerivAt_pow j x).const_mul (n.choose j:ℝ)).mul
    (((hasDerivAt_id x).const_sub 1).pow (n-j)))
  convert h using 1
  have h₁ : x^j=x^(j-1)*x := by rw [←pow_succ,Nat.sub_add_cancel (show 1≤j by omega)]
  have h₂ : (1-x)^(n-j)=(1-x)^(n-j-1)*(1-x) := by
    rw [←pow_succ,Nat.sub_add_cancel (show 1≤n-j by omega)]
  simp only [id_eq,Pi.pow_apply,Nat.cast_sub hn.le]
  rw [h₁,h₂]
  ring

/-- The binomial mass as a function of its success probability increases to
its mode parameter j/n and decreases afterwards. -/
theorem binMass_unimodal {n j : ℕ} (hj : 0<j) (hn : j<n) :
    MonotoneOn (binMass n j) (Set.Icc 0 ((j:ℝ)/n)) ∧
    AntitoneOn (binMass n j) (Set.Icc ((j:ℝ)/n) 1) := by
  have np : (0:ℝ)<n := by exact_mod_cast (hj.trans hn)
  have unit : (j:ℝ)/n ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) np.le,(div_le_one np).mpr (by exact_mod_cast hn.le)⟩
  have diff : Differentiable ℝ (binMass n j) := fun x => (binMass_derivative hj hn x).differentiableAt
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) diff.continuous.continuousOn diff.differentiableOn
    intro x hx
    have hm := interior_subset hx
    rw [(binMass_derivative hj hn x).deriv]
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hm.1 _)) (pow_nonneg (sub_nonneg.mpr (hm.2.trans unit.2)) _)
    · have h := (le_div_iff₀ np).mp hm.2
      linarith
  · apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) diff.continuous.continuousOn diff.differentiableOn
    intro x hx
    have hm := interior_subset hx
    rw [(binMass_derivative hj hn x).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unit.1.trans hm.1) _)) (pow_nonneg (sub_nonneg.mpr hm.2) _)
    · have h := (div_le_iff₀ np).mp hm.1
      linarith

/-- The entire binomial grid sum is at most its integral divided by the mesh,
plus the height of a single atom, even when the mode is between grid points. -/
theorem binMass_grid {n j u : ℕ} (hj : 0<j) (hn : j<n) (hu : 0<u) :
    (∑ b ∈ Finset.range u, binMass n j ((b:ℝ)/u)) ≤
      (u:ℝ)/((n:ℝ)+1) + binMass n j ((j:ℝ)/n) := by
  let P := binTail (n+1) (j+1)
  let f := binMass n j
  let p := (j:ℝ)/n
  let x (b : ℕ) := (b:ℝ)/u
  let h := ⌊(u:ℝ)*p⌋₊
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have np : (0:ℝ)<n := by exact_mod_cast (hj.trans hn)
  have p0 : 0≤p := div_nonneg (Nat.cast_nonneg _) np.le
  have p1 : p<1 := (div_lt_one np).mpr (by exact_mod_cast hn)
  have hu' : h<u := (Nat.floor_lt (mul_nonneg up.le p0)).mpr (by nlinarith)
  have hl : x h≤p := (div_le_iff₀ up).mpr (by simpa [h,mul_comm] using Nat.floor_le (mul_nonneg up.le p0))
  have hr : p≤x (h+1) := by
    apply (le_div_iff₀ up).mpr
    push_cast
    have := Nat.lt_floor_add_one ((u:ℝ)*p)
    change p*u ≤ (⌊(u:ℝ)*p⌋₊:ℝ)+1
    nlinarith
  have xm {b : ℕ} (hb : b≤u) : x b ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) up.le,(div_le_one up).mpr (by exact_mod_cast hb)⟩
  have mono {b c : ℕ} (bc : b≤c) : x b≤x c :=
    (div_le_div_iff_of_pos_right up).mpr (by exact_mod_cast bc)
  let B := min (f (x h)) (f (x (h+1)))
  let g (b : ℕ) := if b<h then f (x b) else if b=h then B else f (x (b+1))
  let corr (b : ℕ) := if h<b then f (x b)-f (x h) else 0
  have uni := binMass_unimodal hj hn
  have hd (z : ℝ) : deriv (fun y => P.eval y) z = ((n:ℝ)+1)*f z := by
    rw [Polynomial.deriv,show P.derivative = _ from binTail_derivative n j (by omega),eval_mul,eval_C]
    simp [f,bernsteinPolynomial,binMass]
  have inc (b : ℕ) (hb : b<u) :
      ((n:ℝ)+1)*g b/u ≤ P.eval (x (b+1))-P.eval (x b) := by
    have h₀ := xm hb.le
    have h₁ := xm (show b+1≤u by omega)
    have xy : x b≤x (b+1) := mono (by omega)
    have lower (z : ℝ) (hz : z ∈ Set.Icc (x b) (x (b+1))) : g b ≤ f z := by
      have xz : 0≤z := h₀.1.trans hz.1
      have zy : z≤1 := hz.2.trans h₁.2
      rcases lt_trichotomy b h with old | rfl | later
      · simp only [g,if_pos old]
        have pz : z≤p := hz.2.trans ((mono (show b+1≤h by omega)).trans hl)
        exact uni.1 ⟨h₀.1,hz.1.trans pz⟩ ⟨xz,pz⟩ hz.1
      · simp only [g,lt_self_iff_false,if_false,if_true]
        by_cases half : z≤p
        · exact (min_le_left _ _).trans (uni.1 ⟨h₀.1,hl⟩ ⟨xz,half⟩ hz.1)
        · exact (min_le_right _ _).trans (uni.2 ⟨le_of_not_ge half,zy⟩ ⟨hr,h₁.2⟩ hz.2)
      · simp only [g,if_neg (by omega : ¬b<h),if_neg (by omega : b≠h)]
        have pz := (hr.trans (mono (show h+1≤b by omega))).trans hz.1
        exact uni.2 ⟨pz,zy⟩ ⟨pz.trans hz.2,h₁.2⟩ hz.2
    have hc := (convex_Icc (x b) (x (b+1))).mul_sub_le_image_sub_of_le_deriv
      P.differentiable.continuous.continuousOn P.differentiable.differentiableOn
      (C:=((n:ℝ)+1)*g b) (fun z hz => by rw [hd]; exact mul_le_mul_of_nonneg_left (lower z (interior_subset hz)) (by positivity))
      (x b) ⟨le_rfl,xy⟩ (x (b+1)) ⟨xy,le_rfl⟩ xy
    have xx : x (b+1)-x b=1/(u:ℝ) := by dsimp [x]; push_cast; ring
    simpa only [xx,mul_one_div] using hc
  have sm := Finset.sum_le_sum (fun b hb => inc b (Finset.mem_range.mp hb))
  have x1 : x u=1 := div_self up.ne'
  have x0 : x 0=0 := by simp [x]
  have ha : P.eval 0=0 := binTail_zero _ _ (by omega)
  have hb : P.eval 1=1 := binTail_one _ _ (by omega)
  simp only [div_eq_mul_inv] at sm
  rw [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_range_sub (fun b => P.eval (x b)),
    x0,x1,ha,hb,sub_zero,←div_eq_mul_inv] at sm
  have grid : ∑ b ∈ Finset.range u, g b ≤ (u:ℝ)/((n:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [(div_le_iff₀ up).mp sm]
  have hg (b : ℕ) : g b = f (x b)+(corr (b+1)-corr b) -
      (if b=h then f (x (h+1))-B else 0) := by
    rcases lt_trichotomy b h with old | rfl | later
    · simp [g,corr,old,old.ne,show ¬h<b+1 by omega,show ¬h<b by omega]
    · simp [g,corr]
    · simp [g,corr,later,show h<b+1 by omega,show ¬b<h by omega,show b≠h by omega]
  simp only [hg,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_range_sub corr,
    Finset.sum_ite_eq',Finset.mem_range.mpr hu',if_true] at grid
  have ch : corr 0=0 := by simp [corr]
  have cu : corr u = f (x u)-f (x h) := by simp [corr,hu']
  rw [ch,cu,sub_zero] at grid
  have L : f (x h)≤f p := uni.1 ⟨(xm hu'.le).1,hl⟩ ⟨p0,le_rfl⟩ hl
  have R : f (x (h+1))≤f p := uni.2 ⟨le_rfl,p1.le⟩ ⟨hr,(xm (show h+1≤u by omega)).2⟩ hr
  have last : 0≤f (x u) := binMass_nonneg (xm le_rfl) _ _
  change ∑ b ∈ Finset.range u, f (x b) ≤ (u:ℝ)/((n:ℝ)+1)+f p
  dsimp [B] at grid
  rcases le_total (f (x h)) (f (x (h+1))) with hle | hle
  · rw [min_eq_left hle] at grid; linarith
  · rw [min_eq_right hle] at grid; linarith

end LongCycle.Series
