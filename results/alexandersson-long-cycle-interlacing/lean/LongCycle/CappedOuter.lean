import LongCycle.CappedGeometry
import LongCycle.WindowIncrement
import LongCycle.SharpPeak

noncomputable section
namespace LongCycle.Series

/-- The four outer hypotheses for the occupancy-weighted crossing centers. -/
def OccupancyOuterRange (n k J : ℕ) : Prop :=
  let z := occupancyCenter n k
  (∀ j : ℕ, 1≤j → j<J → (n:ℝ)/J ≤ z j-2/5 ∧ z j-2/5<z j+2/5) ∧
  (∀ j : ℕ, 1≤j → j+1<J → z (j+1)+2/5 ≤ z j-2/5) ∧
  (∀ j : ℕ, 1≤j → j<J → scaledValue n k (z j-2/5)*scaledValue n k (z j+2/5)<0) ∧
  ∀ j : ℕ, 1≤j → j<J → ∀ s ∈ Set.Ioo (z j-2/5) (z j+2/5), scaledValue n k s=0 →
    0<(-1:ℝ)^(j+1)*scaledValue (n+1) k s

theorem increment_upto_64 {n k j : ℕ} (hk : 32768≤k) (lo : 2*k-1≤n) (hi : n≤64*k)
    (cut : (j:ℝ)≤Real.sqrt n/2) (u : ℕ) :
    0≤relativeIncrement n k u ∧ relativeIncrement n k u ≤ 1/4+abs ((u:ℝ)-j)/16 := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have big : (32768:ℝ)≤k := by exact_mod_cast hk
  have L : (n:ℝ)≤64*k := by exact_mod_cast hi
  by_cases zz : u=0
  · subst u; simp [relativeIncrement]; positivity
  have up : 0<u := by omega
  refine ⟨increment_nonnegative (by omega) (by omega) up,?_⟩
  have hsq := (sq_le_sq₀ (Nat.cast_nonneg j) (by positivity : 0≤Real.sqrt (n:ℝ)/2)).mpr cut
  have sq := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  have small : (j:ℝ)/k ≤ 1/40 := by
    apply (div_le_iff₀ kp).mpr
    apply (sq_le_sq₀ (Nat.cast_nonneg j) (by positivity)).mp
    nlinarith only [hsq,sq,L,mul_le_mul_of_nonneg_right big kp.le]
  have height : 300 ≤ Real.sqrt (3*(k:ℝ)-2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have ratio : (n:ℝ)/k ≤ 64 := (div_le_iff₀ kp).mpr L
  have peak : ((n:ℝ)/k)/Real.sqrt (3*(k:ℝ)-2) ≤ 64/300 :=
    div_le_div₀ (by norm_num) ratio (by norm_num) height
  have absu : (u:ℝ) ≤ j+abs ((u:ℝ)-j) := by linarith [le_abs_self ((u:ℝ)-j)]
  have sep := div_le_div_of_nonneg_left (abs_nonneg ((u:ℝ)-j)) (by norm_num : (0:ℝ)<16) (by linarith : (16:ℝ) ≤ k)
  have eq := div_le_div_of_nonneg_right absu kp.le
  rw [add_div] at eq
  linarith only [eq,sep,small,peak,increment_after_transition (by omega : 2≤k) lo up]

/-- Turn two-sided geometric decay and an affine increment bound into signs
of the actual permutation sums on the entire weighted crossing bracket. -/
theorem occupancy_signs_from_bounds {n k j : ℕ} (kk : 2≤k) (kn : k≤n) (hj : 0<j)
    (above : 2/5<occupancyCenter n k j)
    (delta : ∀ u : ℕ, 0≤relativeIncrement n k u ∧ relativeIncrement n k u≤1/4+abs ((u:ℝ)-j)/16)
    (tails : ∀ s ∈ Set.Icc (occupancyCenter n k j-2/5) (occupancyCenter n k j+2/5),
      (∀ i<j, occupancyWeight n k (j-1-i) s ≤ occupancyWeight n k j s/10*(1/10:ℝ)^i) ∧
      (∀ i : ℕ, occupancyWeight n k (i+(j+2)) s ≤ occupancyWeight n k (j+1) s/10*(1/10:ℝ)^i)) :
    let z := occupancyCenter n k j
    0<(-1:ℝ)^j*scaledValue n k (z+2/5) ∧
    0<(-1:ℝ)^(j+1)*scaledValue n k (z-2/5) ∧
    ∀ s ∈ Set.Icc (z-2/5) (z+2/5), 0<(-1:ℝ)^(j+1)*(scaledValue (n+1) k s-(j:ℝ)*scaledValue n k s) := by
  let z := occupancyCenter n k j
  let I := Set.Icc (z-2/5) (z+2/5)
  have np : 0<n := by omega
  have wmass (u : ℕ) (s : ℝ) : occupancyWeight n k u s = mass n k u s := occupancyWeight_eq _ _ _ np s
  have run (s : ℝ) (hs : s∈I) :
      (occupancyWeight n k (j+1) s≤5/7*occupancyWeight n k j s → 0<(-1:ℝ)^j*scaledValue n k s) ∧
      (occupancyWeight n k j s≤5/7*occupancyWeight n k (j+1) s → 0<(-1:ℝ)^(j+1)*scaledValue n k s) ∧
      0<(-1:ℝ)^(j+1)*(scaledValue (n+1) k s-(j:ℝ)*scaledValue n k s) := by
    have sp : 0<s := by
      have h := hs.1
      change z-2/5≤s at h
      change _ < z at above
      linarith
    let w := fun u => occupancyWeight n k u s
    have H : HasSum (fun u : ℕ => (-1:ℝ)^u*w u) (scaledValue n k s) := by
      apply (tail_expansion (n:=n) kk np sp).congr_fun
      intro u; simp [w,wmass,mass,mul_assoc]
    have G : HasSum (fun u : ℕ => (-1:ℝ)^u*w u*((u:ℝ)-j+relativeIncrement n k u))
        (scaledValue (n+1) k s-(j:ℝ)*scaledValue n k s) := by
      simpa only [w,wmass] using shifted_tail kk kn sp (j:ℝ)
    have wp (u : ℕ) (up : 0<u) : 0<w u := by change 0<occupancyWeight n k u s; rw [wmass]; exact mass_pos kk kn up _
    obtain ⟨L,R⟩ := tails s hs
    exact sharp_peak_signs_tenth H G (fun u => occupancyWeight_nonneg_all kk kn u s)
      (wp j hj) (wp _ (by omega)) (occupancyWeight_balance_all kk kn hj hs.2) L R delta
  have ends := occupancyWeight_ends_all kk kn hj
  have L : z-2/5 ∈ I := ⟨le_rfl,by linarith⟩
  have R : z+2/5 ∈ I := ⟨by linarith,le_rfl⟩
  exact ⟨(run _ R).1 ends.1,(run _ L).2.1 ends.2,fun s hs => (run s hs).2.2⟩

private theorem capped_signs {n k j : ℕ} {D : ℝ} (hk : 32768≤k) (lo : 2*k-1≤n) (hi : n≤64*k)
    (hj : 0<j) (hD : 0≤D) (ratio : (n:ℝ)/k≤Real.exp D) (cut : (j:ℝ) ≤ Real.sqrt n/2)
    (sz : (2*D+3)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ)) :
    let z := occupancyCenter n k j
    0<(-1:ℝ)^j*scaledValue n k (z+2/5) ∧
    0<(-1:ℝ)^(j+1)*scaledValue n k (z-2/5) ∧
    ∀ s ∈ Set.Icc (z-2/5) (z+2/5), 0<(-1:ℝ)^(j+1)*(scaledValue (n+1) k s-(j:ℝ)*scaledValue n k s) := by
  have kk : 2≤k := by omega
  have kn : k≤n := by omega
  apply occupancy_signs_from_bounds kk kn hj _ (increment_upto_64 hk lo hi cut)
    (fun s hs => bounded_center_tails kk kn hj hD ratio sz hs)
  have h := bounded_center_above kk kn hj hD ratio sz
  have pos : (0:ℝ)≤(n:ℝ)/((j:ℝ)+1) := by positivity
  linarith

theorem capped_index {n j : ℕ} {c D α : ℝ} (hn : 62500≤n) (_hc : 0<c) (hD : 0≤D)
    (coef : 1/c+1/250≤α) (loss : (2*D+3)*α^2≤99/100) (hj : j<endpointIndex n c) :
    (2*D+3)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ) := by
  let r := Real.sqrt (n:ℝ)
  have sr : 250≤r := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by exact_mod_cast hn)
  have rn : 0≤r := Real.sqrt_nonneg _
  have h := Nat.lt_ceil.mp hj
  change (j:ℝ)<r/c at h
  have margin := mul_le_mul_of_nonneg_right coef rn
  have lim : (j:ℝ)+1≤α*r := by
    rw [div_eq_mul_inv] at h
    simp only [one_div] at margin
    nlinarith only [h,margin,sr]
  have pos : 0≤α*r := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have sq := (sq_le_sq₀ (by positivity) pos).mpr lim
  have hh := mul_le_mul_of_nonneg_left sq (show 0≤2*D+3 by positivity)
  rw [mul_pow,show r^2=(n:ℝ) by exact Real.sq_sqrt (Nat.cast_nonneg _),←mul_assoc] at hh
  have l := mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg n : (0:ℝ)≤n)
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have nb : (62500:ℝ)≤n := by exact_mod_cast hn
  linarith only [hh,l,nb]

theorem bounded_cycle_outer {n k : ℕ} {c D α : ℝ} (hk : 32768≤k) (lo : 2*k-1≤n) (hi : n≤64*k)
    (hc : 2≤c) (hD : 0≤D) (ratio : (n:ℝ)/k≤Real.exp D)
    (coef : 1/c+1/250≤α) (loss : (2*D+3)*α^2≤99/100) :
    OccupancyOuterRange n k (endpointIndex n c) := by
  let J := endpointIndex n c
  have cp : 0<c := by linarith
  have kk : 2≤k := by omega
  have kn : k≤n := by omega
  have sz (j : ℕ) (hj : j<J) :
      (2*D+3)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ) := capped_index (by omega) cp hD coef loss hj
  have cut (j : ℕ) (hj : j<J) : (j:ℝ)≤Real.sqrt n/2 := (Nat.lt_ceil.mp hj).le.trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hc)
  refine ⟨?_,?_,?_,?_⟩
  · intro j hp hj
    have above := bounded_center_above kk kn hp hD ratio (sz j hj)
    have jj : (j:ℝ)+1≤J := by exact_mod_cast (show j+1≤J from hj)
    have adj := div_le_div_of_nonneg_left (Nat.cast_nonneg n : (0:ℝ)≤n)
      (by positivity : (0:ℝ)<(j:ℝ)+1) jj
    exact ⟨by change (n:ℝ)/J ≤ occupancyCenter n k j-2/5; linarith,by linarith⟩
  · intro j hp hj
    have gap := bounded_centers_separated kk kn hp hD ratio (sz j (by omega))
    linarith
  · intro j hp hj
    obtain ⟨a,b,_⟩ := capped_signs hk lo hi hp hD ratio (cut j hj) (sz j hj)
    have both := mul_pos b a
    rw [mul_mul_mul_comm,←pow_add,show j+1+j=1+2*j by omega,pow_add,pow_mul] at both
    norm_num at both
    exact both
  · intro j hp hj s hs hz
    have inc := (capped_signs hk lo hi hp hD ratio (cut j hj) (sz j hj)).2.2 s ⟨hs.1.le,hs.2.le⟩
    simpa only [hz,mul_zero,sub_zero] using inc

/-- All actual outer signs and bracket geometry for degrees up to 64 times
the cycle threshold, with an explicit threshold and moving cutoff. -/
theorem bounded_cycle_outer_64 {n k : ℕ} {c : ℝ} (hk : 32768≤k) (lo : 2*k-1≤n) (hi : n≤64*k)
    (hc : 7/2≤c) : OccupancyOuterRange n k (endpointIndex n c) := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have cap : (n:ℝ)/k≤64 := (div_le_iff₀ kp).mpr (by exact_mod_cast hi)
  have logcap : (64:ℝ)≤Real.exp (21/5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤21/5) 13
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  apply bounded_cycle_outer (D:=21/5) (α:=29/100) hk lo hi (by linarith) (by norm_num) (cap.trans logcap) _ (by norm_num)
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7/2) hc
  linarith

/-- At a smaller degree-to-threshold ratio, the narrower cutoff c=3 suffices. -/
theorem bounded_cycle_outer_16 {n k : ℕ} {c : ℝ} (hk : 32768≤k) (lo : 2*k-1≤n) (hi : n≤16*k)
    (hc : 3≤c) : OccupancyOuterRange n k (endpointIndex n c) := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have cap : (n:ℝ)/k≤16 := (div_le_iff₀ kp).mpr (by exact_mod_cast hi)
  have logcap : (16:ℝ)≤Real.exp (14/5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤14/5) 11
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  apply bounded_cycle_outer (D:=14/5) (α:=27/80) hk lo (by omega) (by linarith) (by norm_num)
    (cap.trans logcap) _ (by norm_num)
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) hc
  linarith

end LongCycle.Series
