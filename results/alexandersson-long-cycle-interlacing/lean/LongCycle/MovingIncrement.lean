import LongCycle.OccupancyBounds

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

private theorem adjacent_binMass (n i : ℕ) (hi : i<n) (p : ℝ) :
    binMass n (i+1) p * (((i:ℝ)+1)*(1-p)) =
    binMass n i p * (((n:ℝ)-i)*p) := by
  have h : (n.choose (i+1):ℝ)*((i:ℝ)+1)=(n.choose i:ℝ)*((n:ℝ)-i) := by
    rw [←Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold binMass
  rw [show n-i=n-(i+1)+1 by omega,pow_succ (1-p),pow_succ p]
  linear_combination p^i*(1-p)^(n-(i+1))*p*(1-p)*h

/-- If the initial binomial index is below the mean, its next `M` entries
are each at least half its mass whenever the variance is at least `2 M²`. -/
private theorem binMass_below_mean {n j M : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hM : 0<M) (hvar : 2*(M:ℝ)^2 ≤ n*p*(1-p))
    (hj : (j:ℝ) ≤ n*p) : binMass n j p ≤ 2/(M:ℝ) := by
  have Mpos : (0:ℝ) < M := by exact_mod_cast hM
  have Mone : (1:ℝ) ≤ M := by exact_mod_cast hM
  have comp : 0<1-p := sub_pos.mpr hp.2
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hμ : n*p*(1-p) ≤ n*(1-p) := by
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn hp.2.le) comp.le
  have edge : j+M ≤ n := by
    have mm := mul_le_mul_of_nonneg_right Mone Mpos.le
    exact_mod_cast (show (j:ℝ)+(M:ℝ) ≤ n by nlinarith only [hj,hvar,hμ,mm,Mpos])
  let a : ℝ := 1-1/(2*(M:ℝ))
  have loss : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith
  have step (i : ℕ) (hi : i<M) :
      a * binMass n (j+i) p ≤ binMass n (j+i+1) p := by
    have hix : (j:ℝ)+i ≤ n*p+(M:ℝ)-1 := by
      have : (i:ℝ)+1≤M := by exact_mod_cast hi
      linarith
    have den : 0<(((j+i:ℕ):ℝ)+1)*(1-p) := mul_pos (by positivity) comp
    have hc : a*((((j+i:ℕ):ℝ)+1)*(1-p)) ≤ ((n:ℝ)-((j+i:ℕ):ℝ))*p := by
      dsimp [a]
      push_cast
      by_cases far : (j:ℝ)+i+1≤n*p
      · have : 1-1/(2*(M:ℝ)) ≤ 1 := by have := one_div_nonneg.mpr (by positivity : (0:ℝ)≤2*M); linarith
        have hden : 0≤((j:ℝ)+i+1)*(1-p) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right this hden,far,hp.1]
      · have hh := mul_le_mul_of_nonneg_right (le_of_not_ge far) comp.le
        field_simp [Mpos.ne']
        nlinarith only [hvar,hh,mul_le_mul_of_nonneg_right hix Mpos.le,
          mul_nonneg Mpos.le hp.1.le]
    have adj := adjacent_binMass n (j+i) (by omega) p
    apply le_of_mul_le_mul_right _ den
    rw [adj,mul_assoc]
    calc
      _ = binMass n (j+i) p * (a*((((j+i:ℕ):ℝ)+1)*(1-p))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (binMass_nonneg ⟨hp.1.le,hp.2.le⟩ _ _)
  have chain (i : ℕ) (hi : i≤M) : a^i * binMass n j p ≤ binMass n (j+i) p := by
    induction i with
    | zero => simp
    | succ i ih =>
      have this := mul_le_mul_of_nonneg_left (ih (by omega)) loss
      calc
        _ ≤ a * binMass n (j+i) p := by simpa only [pow_succ',mul_assoc] using this
        _ ≤ _ := step i (by omega)
  have flat (i : ℕ) (hi : i<M) : binMass n j p/2 ≤ binMass n (j+i) p := by
    have hlow : -2 ≤ -(1/(2*(M:ℝ))) := by linarith only [loss,show a=1-1/(2*(M:ℝ)) by rfl]
    have hb := one_add_mul_le_pow hlow i
    have ir : (i:ℝ)≤M := by exact_mod_cast hi.le
    have hh : (i:ℝ)*(1/(2*(M:ℝ))) ≤ 1/2 := by
      rw [mul_one_div]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have ha : 1/2 ≤ a^i := by dsimp [a]; rw [sub_eq_add_neg]; linarith
    calc
      _ ≤ a^i * binMass n j p := by simpa [div_eq_mul_inv,mul_comm] using
          mul_le_mul_of_nonneg_right ha (binMass_nonneg ⟨hp.1.le,hp.2.le⟩ n j)
      _ ≤ _ := chain i hi.le
  have total : ∑ i ∈ Finset.range M, binMass n (j+i) p ≤ 1 := by
    rw [←binMass_total n p,←Nat.add_sub_cancel_left j M] -- rewrite the interval length below
    rw [←Finset.sum_Ico_eq_sum_range (f:=fun i => binMass n i p)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2; omega)
    · intro i _ _
      exact binMass_nonneg ⟨hp.1.le,hp.2.le⟩ _ _
  have hh := Finset.sum_le_sum (fun i hi => flat i (Finset.mem_range.mp hi))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  exact (le_div_iff₀ Mpos).mpr (by nlinarith only [hh,total])

/-- A variance-only bound for any atom of a binomial law. -/
theorem binMass_of_large_variance {n j M : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hj : j≤n) (hM : 0<M) (hv : 2*(M:ℝ)^2 ≤ n*p*(1-p)) :
    binMass n j p ≤ 2/(M:ℝ) := by
  by_cases below : (j:ℝ) ≤ n*p
  · exact binMass_below_mean hp hM hv below
  have symm : binMass n (n-j) (1-p) = binMass n j p := by
    rw [binMass,binMass,Nat.choose_symm hj,Nat.sub_sub_self hj,sub_sub_cancel]
    ring
  rw [←symm]
  apply binMass_below_mean ⟨by linarith [hp.2],by linarith [hp.1]⟩ hM
  · rw [sub_sub_cancel]; nlinarith only [hv]
  · rw [Nat.cast_sub hj]; linarith

/-- The occupancy increment is small uniformly in the cycle threshold when
the color count is at most a constant times the fifth root of the degree. -/
theorem increment_small_color_count {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (hu : 0<u)
    (hsize : 1024*u^5 ≤ n) : relativeIncrement n k u ≤ 1/4 := by
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have low : 1/(u:ℝ) ≤ occupancy n k u := occupancy_lower hk hn hu
  have qp : 0<occupancy n k u := (one_div_pos.mpr up).trans_le low
  have ur : (1:ℝ)≤u := by exact_mod_cast hu
  have increment := binomial_occupancy_update (n:=n) hk (by omega) hu
  let f (b : ℕ) := binMass n (k-1) ((b:ℝ)/u) * occupancy (n+1-k) k (u-b)
  rw [show n+1-k=n-(k-1) by omega] at increment
  change _ = ∑ b ∈ Finset.range (u+1), (binMass n (k-1) ((b:ℝ)/u))*occupancy (n-(k-1)) k (u-b) at increment
  rw [show n-(k-1)=n+1-k by omega] at increment
  change _ = ∑ b ∈ Finset.range (u+1), f b at increment
  have term (b : ℕ) (hb : b≤u) : f b ≤ 1/(8*(u:ℝ)^2) := by
    by_cases zz : b=0
    · subst b; simp [f,binMass,zero_pow (show k-1≠0 by omega)]
    by_cases top : b=u
    · subst b; simp [f,binMass,div_self up.ne',zero_pow (show n-(k-1)≠0 by omega)]
    let p := (b:ℝ)/u
    have pp : p ∈ Set.Ioo 0 1 := ⟨div_pos (by exact_mod_cast (show 0<b by omega)) up,
        (div_lt_one up).mpr (by exact_mod_cast (show b<u by omega))⟩
    have b₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1≤b by omega)
    have b₂ : (b:ℝ)+1 ≤ u := by exact_mod_cast (show b+1≤u by omega)
    have u₂ : (2:ℝ)≤u := by linarith
    have prob : (1:ℝ) ≤ 2*(u:ℝ)*p*(1-p) := by
      dsimp [p]
      field_simp [up.ne']
      nlinarith only [mul_nonneg (show 0≤(b:ℝ)-1 by linarith) (show 0≤(u:ℝ)-b-1 by linarith),u₂]
    have M : 0<16*u^2 := by positivity
    have hv : 2*((16*u^2:ℕ):ℝ)^2 ≤ n*p*(1-p) := by
      push_cast
      have big : 1024*(u:ℝ)^5 ≤ n := by exact_mod_cast hsize
      have hh := mul_le_mul_of_nonneg_right big (mul_nonneg pp.1.le (sub_nonneg.mpr pp.2.le))
      have ss := mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ 512*(u:ℝ)^4)
      nlinarith only [hh,ss]
    have lim := binMass_of_large_variance (j:=k-1) pp (by omega) M hv
    have mass := mul_le_of_le_one_right (binMass_nonneg ⟨pp.1.le,pp.2.le⟩ n (k-1))
      (occupancy_upper k hk (u-b) (n+1-k))
    change _ * occupancy (n+1-k) k (u-b) ≤ _ 
    exact mass.trans (lim.trans_eq (by push_cast; ring))
  have bound := Finset.sum_le_sum (fun b (hb:b ∈ Finset.range (u+1)) =>
    term b (Nat.le_of_lt_succ (Finset.mem_range.mp hb)))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at bound
  rw [←increment] at bound
  apply (div_le_iff₀ qp).mpr
  have hh : ((u:ℝ)+1)*(1/(8*(u:ℝ)^2)) ≤ (1/4)*(1/(u:ℝ)) := by
    field_simp [up.ne']
    linarith
  exact bound.trans (hh.trans (mul_le_mul_of_nonneg_left low (by norm_num)))

end LongCycle.Series
