import LongCycle.ConditionalUniform

noncomputable section
namespace LongCycle.Series

/-- In the remaining large-ratio transition of moving parameters the global
relative increment grows at most linearly in distance from the peak index.
Close to it we use the local occupancy lower bound; far from it the unweighted
degree-to-threshold estimate already suffices. -/
theorem high_ratio_increment {n k j : ℕ} (hk : 100000000≤k) (hn : 64*k≤n)
    (moving : Real.sqrt n≤4*(k:ℝ)) (cut : (j:ℝ)≤Real.sqrt n/3)
    (Q : ∀ u : ℕ, 0<u → (u:ℝ)≤2*Real.sqrt n →
      99/100 ≤ (5+8*(u:ℝ)*k/n)*occupancy n k u) (u : ℕ) :
    0≤relativeIncrement n k u ∧ relativeIncrement n k u≤1/4+abs ((u:ℝ)-j)/16 := by
  by_cases zz : u=0
  · subst u; simp [relativeIncrement]; positivity
  have ku : 2≤k := by omega
  have up : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have big : (100000000:ℝ)≤k := by exact_mod_cast hk
  have L : 64*(k:ℝ)≤n := by exact_mod_cast hn
  let r := Real.sqrt n
  let a := Real.sqrt k
  let t := Real.sqrt (3*(k:ℝ)-2)
  have rp : 0<r := Real.sqrt_pos.mpr np
  have ap : 0<a := Real.sqrt_pos.mpr kp
  have r2 : r^2=(n:ℝ) := Real.sq_sqrt np.le
  have a2 : a^2=(k:ℝ) := Real.sq_sqrt kp.le
  have t2 : t^2=3*(k:ℝ)-2 := Real.sq_sqrt (by linarith)
  have rb : 10000≤r := (Real.le_sqrt (by norm_num) np.le).mpr (by nlinarith only [L,big])
  have tb : 10000≤t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have tp : 0<t := by linarith
  have dr := increment_nonnegative (n:=n) (u:=u) ku (by omega) (by omega)
  refine ⟨dr,?_⟩
  change _ ≤ r/3 at cut
  change r≤4*(k:ℝ) at moving
  by_cases near : (u:ℝ) ≤ (3/8)*r
  · have den := Q u (by omega) (by change (u:ℝ)≤2*r; linarith)
    have num := occupancy_increment_numerator (n:=n) ku (by omega) (by omega : 0<u)
    change occupancy n k u*relativeIncrement n k u ≤ (u:ℝ)/((n:ℝ)+1)+1/t at num
    have pos : 0≤5+8*(u:ℝ)*k/n := by positivity
    have cg := mul_le_mul_of_nonneg_right den dr
    have num' := num.trans (add_le_add_right (div_le_div_of_nonneg_left up.le np (by linarith : (n:ℝ)≤n+1)) _)
    have cm := mul_le_mul_of_nonneg_left num' pos
    have y : (u:ℝ)/r ≤ 3/8 := (div_le_iff₀ rp).mpr near
    have x : a/r ≤ 1/8 := by
      apply (div_le_iff₀ rp).mpr
      apply (sq_le_sq₀ ap.le (by positivity)).mp
      nlinarith only [r2,a2,L]
    have z : a/t ≤ 3/5 := by
      apply (div_le_iff₀ tp).mpr
      apply (sq_le_sq₀ ap.le (by positivity)).mp
      nlinarith only [t2,a2,big]
    have ratio : (k:ℝ)/n ≤ 1/64 := (div_le_iff₀ np).mpr (by linarith)
    have e1 : 5*(u:ℝ)/n≤1/1000 := by
      apply (div_le_iff₀ np).mpr
      nlinarith only [r2,mul_le_mul_of_nonneg_right rb rp.le,near,rp]
    have e2 : 5/t≤1/1000 := (div_le_iff₀ tp).mpr (by linarith)
    have e3 : ((u:ℝ)/r)^2*((k:ℝ)/n) ≤ (3/8:ℝ)^2*(1/64) :=
      mul_le_mul ((sq_le_sq₀ (by positivity) (by norm_num)).mpr y) ratio (by positivity) (by norm_num)
    have e4 : ((u:ℝ)/r)*(a/r)*(a/t) ≤ (3/8:ℝ)*(1/8)*(3/5) :=
      mul_le_mul (mul_le_mul y x (by positivity) (by norm_num)) z (by positivity) (by norm_num)
    have eq : (5+8*(u:ℝ)*k/n)*((u:ℝ)/n+1/t) =
        5*(u:ℝ)/n+5/t+8*(((u:ℝ)/r)^2*((k:ℝ)/n))+8*(((u:ℝ)/r)*(a/r)*(a/t)) := by
      rw [←r2,←a2]
      field_simp; ring
    rw [eq] at cm
    have upper : relativeIncrement n k u≤1/4 := by nlinarith only [cm,cg,e1,e2,e3,e4]
    exact upper.trans (le_add_of_nonneg_right (by positivity))
  · have far : (3/8)*r < (u:ℝ) := lt_of_not_ge near
    have delta : (u:ℝ)≤9*((u:ℝ)-j) := by linarith only [far,cut]
    have global := increment_after_transition (k:=k) (n:=n) ku (by omega) (show 0<u by omega)
    change relativeIncrement n k u ≤ (u:ℝ)/k + ((n:ℝ)/k)/t at global
    have ratio : (n:ℝ)/k ≤ 4*r := (div_le_iff₀ kp).mpr (by nlinarith only [r2,mul_le_mul_of_nonneg_left moving rp.le])
    have e1 : (u:ℝ)/k ≤ (u:ℝ)/1000 := div_le_div_of_nonneg_left up.le (by norm_num) (by linarith)
    have e2 : ((n:ℝ)/k)/t ≤ (4*r)/10000 := div_le_div₀ (by positivity) ratio (by norm_num) tb
    linarith only [delta,le_abs_self ((u:ℝ)-j),far,up,global,e1,e2]

end LongCycle.Series
