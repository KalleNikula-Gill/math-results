import LongCycle.PhaseDerivative
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace LongCycle
open Complex Real
open scoped BigOperators

def poleWeight (s : ℝ) (k : ℕ) (d : ℤ) := (‖pole s 0‖/‖pole s d‖)^k

theorem pole_norm_sq (s : ℝ) (d : ℤ) :
    ‖pole s d‖^2=s^2+((1-2*(d:ℝ))*Real.pi)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [pole,pow_two]

theorem pole_norm_symm (s : ℝ) (i : ℕ) : ‖pole s (i+1)‖=‖pole s (-i)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [pole_norm_sq,Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_neg]; ring

/-- A telescoping bound for a decreasing reciprocal-square lattice sum. -/
theorem reciprocal_grid {h : ℝ} (hp : 0<h) :
    Summable (fun i : ℕ => 1/(1+h*(i+1))^2) ∧
      (∑' i : ℕ, 1/(1+h*(i+1))^2) ≤ 1/h := by
  let f (i : ℕ) := 1/(1+h*(i:ℝ))
  have diff (i : ℕ) : h*(1/(1+h*(i+1))^2) ≤ f i-f (i+1) := by
    dsimp [f]; push_cast
    have a : 0<1+h*(i:ℝ) := by positivity
    have b : 0<1+h*((i:ℝ)+1) := by positivity
    field_simp
    nlinarith only [sq_nonneg h, mul_nonneg (sq_nonneg h) b.le]
  have grid (N : ℕ) : ∑ i ∈ Finset.range N, 1/(1+h*(i+1))^2 ≤ 1/h := by
    have step := Finset.sum_le_sum (fun (i : ℕ) (_hi : i ∈ Finset.range N) => diff i)
    have tel := Finset.sum_range_sub f N
    have tt : ∑ i ∈ Finset.range N, (f i-f (i+1)) = f 0-f N := by
      rw [←neg_sub (f N) (f 0),←tel,←Finset.sum_neg_distrib]; simp
    rw [←Finset.mul_sum,tt] at step
    have nn : 0≤f N := by dsimp [f]; positivity
    have zz : f 0=1 := by simp [f]
    apply (le_div_iff₀ hp).2
    linarith only [step,nn,zz]
  have pos (i : ℕ) : 0≤1/(1+h*(i+1))^2 := by positivity
  exact ⟨summable_of_sum_range_le pos grid,Real.tsum_le_of_sum_range_le pos grid⟩

def poleScale (k : ℕ) : ℝ := if 12≤k then 17/10 else 1

theorem poleScale_pos (k : ℕ) : 0<poleScale k := by unfold poleScale; split <;> norm_num

theorem quadratic_profile (x : ℝ) (hx : 0≤x) :
    (1+x)^2 ≤ (147/100)*(1+x^2)^2 := by
  have lin : 1+x≤(121/100)*(1+x^2) := by nlinarith only [sq_nonneg (121*x-50)]
  have sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr lin
  nlinarith only [sq,sq_nonneg (1+x^2)]

theorem tail_weight_bound (s : ℝ) (k : ℕ) (hk : 2≤k) (i : ℕ) :
    poleWeight s k ((i:ℤ)+1) ≤ (if 4≤k then (147/100:ℝ) else 2)/
      (1+poleScale k*((2*Real.pi/‖pole s 0‖)*i))^2 := by
  let r := ‖pole s 0‖
  let p := ‖pole s ((i:ℤ)+1)‖
  let x := (2*Real.pi/r)*i
  have rp : 0<r := norm_pos_iff.mpr (pole_ne_zero _ _)
  have pp : 0<p := norm_pos_iff.mpr (pole_ne_zero _ _)
  have xn : 0≤x := by dsimp [x]; positivity
  have wp : 0≤r/p := div_nonneg rp.le pp.le
  have cmp : (1+x^2)*r^2≤p^2 := by
    have eq := pole_norm_sq s ((i:ℤ)+1)
    push_cast at eq
    change _ ≤ p^2
    have rx : x*r=2*Real.pi*i := by dsimp [x]; field_simp
    have rr := radius_sq s
    change r^2=_ at rr
    change p^2=_ at eq
    have xq := congrArg (fun y:ℝ => y^2) rx
    nlinarith only [rr,eq,xq,mul_nonneg (Nat.cast_nonneg i) (sq_nonneg Real.pi)]
  have le1 : r/p≤1 := (div_le_one pp).mpr (by nlinarith only [cmp,sq_nonneg (x*r),rp.le,pp.le])
  have pos : 0<1+x^2 := by positivity
  have sqb : (r/p)^2 ≤ 1/(1+x^2) := by
    rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos pp) pos]; linarith only [cmp]
  let y := poleScale k*x
  have yn : 0≤y := mul_nonneg (poleScale_pos _).le xn
  change (r/p)^k ≤ _/(1+y)^2
  by_cases high : 4≤k
  · rw [if_pos high]
    have step : (r/p)^k ≤ (1/(1+y^2))^2 := by
      by_cases large : 12≤k
      · have lower : 1+y^2 ≤ (1+x^2)^3 := by
          simp [y,poleScale,large]
          nlinarith only [sq_nonneg x,sq_nonneg (x^2),sq_nonneg (x^3)]
        have sixth : (r/p)^6 ≤ 1/(1+y^2) := by
          calc
            _ ≤ (1/(1+x^2))^3 := by simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg _) sqb 3
            _ ≤ _ := by rw [div_pow,one_pow]; exact one_div_le_one_div_of_le (by positivity) lower
        calc
          _ ≤ (r/p)^12 := pow_le_pow_of_le_one wp le1 large
          _ ≤ _ := by simpa only [←pow_mul] using (sq_le_sq₀ (by positivity) (by positivity)).mpr sixth
      · have yy : y=x := by simp [y,poleScale,large]
        rw [yy]
        calc
          _ ≤ (r/p)^4 := pow_le_pow_of_le_one wp le1 high
          _ ≤ _ := by simpa only [←pow_mul] using (sq_le_sq₀ (sq_nonneg _) (by positivity)).mpr sqb
    apply step.trans
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [quadratic_profile y yn]
  · rw [if_neg high,show y=x by simp [y,poleScale,show ¬12≤k by omega]]
    calc
      _ ≤ (r/p)^2 := pow_le_pow_of_le_one wp le1 hk
      _ ≤ _ := sqb
      _ ≤ _ := by
        rw [div_le_div_iff₀ pos (by positivity)]; nlinarith only [sq_nonneg (x-1)]

theorem poleWeightSum_bound (s : ℝ) (k : ℕ) (hk : 2≤k) :
    poleWeightSum s k ≤ 2+(if 4≤k then (147/100:ℝ) else 2)*(‖pole s 0‖/Real.pi)/poleScale k := by
  let h := poleScale k*(2*Real.pi/‖pole s 0‖)
  let c := if 4≤k then (147/100:ℝ) else 2
  let f := poleWeight s k
  have hp : 0<h := mul_pos (poleScale_pos _) (div_pos (by positivity) (norm_pos_iff.mpr (pole_ne_zero _ _)))
  have cp : 0≤c := by dsimp [c]; split <;> norm_num
  let a (i : ℕ) := f ((i:ℤ)+1)
  have sym (i : ℕ) : f (-(i:ℤ))=a i := by simp [f,a,poleWeight,pole_norm_symm]
  have grid := reciprocal_grid hp
  have major := grid.1.mul_left c
  have nonneg (i : ℕ) : 0≤a (i+1) := by dsimp [a,f,poleWeight]; positivity
  have cmp (i : ℕ) : a (i+1) ≤ c*(1/(1+h*(i+1))^2) := by simpa [a,f,c,h,div_eq_mul_inv,mul_assoc] using tail_weight_bound s k hk (i+1)
  have sa := Summable.of_nonneg_of_le nonneg cmp major
  have val : (∑' i, a (i+1))≤c/h := by
    calc
      _ ≤ _ := sa.tsum_le_tsum cmp major
      _ = c*∑' i : ℕ, 1/(1+h*(i+1))^2 := tsum_mul_left
      _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left grid.2 cp
  have a₁ : Summable a := (summable_nat_add_iff 1).mp sa
  have lefta : HasSum (fun i : ℕ => f ((i:ℤ)+1)) (∑' i,a i) := a₁.hasSum
  have righta : HasSum (fun i : ℕ => f (-((i:ℤ)+1))) (∑' i,a (i+1)) := by
    apply sa.hasSum.congr_fun; intro i; simpa using sym (i+1)
  have all := (lefta.of_add_one_of_neg_add_one righta).tsum_eq
  have z : f 0=1 := by simp [f,poleWeight,(norm_pos_iff.mpr (pole_ne_zero s 0)).ne']
  have a₀ : a 0=1 := by simpa using (sym 0).symm.trans (by simpa using z)
  rw [a₁.tsum_eq_zero_add,a₀,z] at all
  change ∑' d : ℤ, ‖(‖pole s 0‖:ℂ)/pole s d‖^k ≤ 2+c*(‖pole s 0‖/Real.pi)/poleScale k
  have ef (d : ℤ) : ‖(‖pole s 0‖:ℂ)/pole s d‖^k=f d := by simp [f,poleWeight]
  simp_rw [ef]
  rw [all,show c*(‖pole s 0‖/Real.pi)/poleScale k = 2*(c/h) by dsimp [h]; field_simp [(poleScale_pos k).ne']]
  linarith only [val]


theorem radius_ratio_bound {n : ℕ} (hn : 256≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) : ‖pole s 0‖/Real.pi ≤ Real.sqrt n := by
  have nn : (0:ℝ)≤n := Nat.cast_nonneg _
  have nlo : (256:ℝ)≤n := by exact_mod_cast hn
  have sqs := (sq_le_sq₀ hs (by positivity)).mpr ht
  have sqn := Real.sq_sqrt nn
  have pl : (3.1:ℝ)≤Real.pi := by linarith only [Real.pi_gt_d2]
  have pu : Real.pi^2≤16 := by nlinarith only [(sq_le_sq₀ Real.pi_pos.le (by norm_num : (0:ℝ)≤4)).mpr Real.pi_lt_four.le]
  have np := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by norm_num) Real.pi_pos.le).mpr pl) nn
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow,radius_sq,div_le_iff₀ (sq_pos_of_pos Real.pi_pos),sqn]
  nlinarith only [sqs,sqn,np,pu,nlo]

/-- A single deduction covers every small, fixed, and unbounded k in the
phase monotonicity test. It uses no computed angular bands. -/
theorem phase_weight_uniform {n k : ℕ} (hn : 256≤n) (hk : 3≤k) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) :
    min ((k-1:ℕ):ℝ) (‖pole s 0‖/Real.pi)*poleWeightSum s k < n := by
  let r := ‖pole s 0‖/Real.pi
  let W := poleWeightSum s k
  have rn : 0≤r := by dsimp [r]; positivity
  have wn : 0≤W := tsum_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have nlo : (256:ℝ)≤n := by exact_mod_cast hn
  have root := radius_ratio_bound hn hs ht
  have sqn := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  have rr : r^2 ≤ n := ((sq_le_sq₀ rn (Real.sqrt_nonneg _)).mpr root).trans_eq sqn
  have root16 : 16≤Real.sqrt n := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  have lin : 16*r ≤ n := by nlinarith only [mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ)≤16),mul_le_mul_of_nonneg_right root16 (Real.sqrt_nonneg (n:ℝ)),sqn]
  have estimate := poleWeightSum_bound s k (by omega)
  change W ≤ 2+(if 4≤k then (147/100:ℝ) else 2)*r/poleScale k at estimate
  change min ((k-1:ℕ):ℝ) r*W < n
  by_cases hi : 12≤k
  · simp only [if_pos (by omega : 4≤k),poleScale,if_pos hi] at estimate
    have e := mul_le_mul (min_le_right ((k-1:ℕ):ℝ) r) estimate wn rn
    nlinarith only [e,lin,rr,nlo]
  by_cases med : 4≤k
  · simp only [if_pos med,poleScale,if_neg hi,div_one] at estimate
    have mm : min ((k-1:ℕ):ℝ) r ≤ 10 := (min_le_left _ _).trans (by exact_mod_cast (show k-1≤10 by omega))
    have e := mul_le_mul mm estimate wn (by norm_num : (0:ℝ)≤10)
    nlinarith only [e,lin,nlo]
  · simp only [if_neg med,poleScale,if_neg hi,div_one] at estimate
    have mm : min ((k-1:ℕ):ℝ) r ≤ 2 := (min_le_left _ _).trans (by exact_mod_cast (show k-1≤2 by omega))
    have e := mul_le_mul mm estimate wn (by norm_num : (0:ℝ)≤2)
    nlinarith only [e,lin,nlo]

theorem principalPhase_strictAnti {n k : ℕ} (hn : 256≤n) (hk : 3≤k) :
    StrictAntiOn (principalPhase n (k-1)) (Set.Icc 0 (3*Real.sqrt n)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun s _ => (principalPhase_deriv n (k-1) s).continuousAt.continuousWithinAt
  · intro s h
    have mem : s ∈ Set.Icc 0 (3*Real.sqrt n) := interior_subset h
    exact principalPhase_deriv_neg mem.1 n (k-1) (by omega) (by
      rw [show k-1+1=k by omega]; exact phase_weight_uniform hn hk mem.1 mem.2)

end LongCycle
