import LongCycle.TwoCycleCenters256

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

private theorem geometric_head {f : ℕ → ℝ} {L b : ℝ} {j : ℕ}
    (hL : 0≤L) (hb : 0≤b) (hb1 : b<1)
    (h : ∀ i<j, |f (j-1-i)| ≤ L*b^i) :
    |∑ i ∈ Finset.range j, f i| ≤ L/(1-b) := by
  have g := (hasSum_geometric_of_lt_one hb hb1).mul_left L
  calc
    _ ≤ ∑ i ∈ Finset.range j, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range j, |f (j-1-i)| := (Finset.sum_range_reflect (fun i => |f i|) j).symm
    _ ≤ ∑ i ∈ Finset.range j, L*b^i := Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
    _ ≤ _ := by
      simpa [div_eq_mul_inv] using (sum_le_hasSum (Finset.range j)
        (fun i _ => mul_nonneg hL (pow_nonneg hb i)) g)

private theorem geometric_tail {f : ℕ → ℝ} {R b S : ℝ} (N : ℕ)
    (H : HasSum f S) (hb : 0≤b) (hb1 : b<1) (h : ∀ i, |f (i+N)| ≤ R*b^i) :
    |S-∑ i ∈ Finset.range N, f i| ≤ R/(1-b) := by
  have tail := (hasSum_nat_add_iff' N).mpr H
  have g := (hasSum_geometric_of_lt_one hb hb1).mul_left R
  simpa [div_eq_mul_inv] using abs_le.mpr
    ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) g.neg tail,
     hasSum_le (fun i => (abs_le.mp (h i)).2) tail g⟩

/-- Signs at the two endpoints and at every root in their bracket.  The
nonnegative first right-tail term at a root tightens the central ratio. -/
theorem one_charge_peak_signs {w d : ℕ → ℝ} {j : ℕ} {S T : ℝ}
    (H : HasSum (fun u : ℕ => (-1:ℝ)^u*w u) S)
    (G : HasSum (fun u : ℕ => (-1:ℝ)^u*w u*((u:ℝ)-j+d u)) T)
    (hw : ∀ u, 0≤w u) (hA : 0<w j) (hB : 0<w (j+1))
    (decayL : ∀ i<j, w (j-1-i) ≤ w j*(33/200)*(11/200:ℝ)^i)
    (decayR : ∀ i : ℕ, w (i+(j+2)) ≤ w (j+1)*(33/200)*(11/200:ℝ)^i)
    (hd : ∀ u : ℕ, 0≤d u ∧ d u ≤ 27/100+|(u:ℝ)-j|/16) :
    (w (j+1) ≤ (25/36)*w j → 0 < (-1:ℝ)^j*S) ∧
    (w j ≤ (25/36)*w (j+1) → 0 < (-1:ℝ)^(j+1)*S) ∧
    (S=0 → 0 < (-1:ℝ)^(j+1)*T) := by
  let σ := (-1:ℝ)^j
  let f (u : ℕ) := σ*((-1:ℝ)^u*w u)
  let g (u : ℕ) := -σ*((-1:ℝ)^u*w u*((u:ℝ)-j+d u))
  have hσ : |σ|=1 := abs_neg_one_pow _
  have sq : σ*σ=1 := by dsimp [σ]; rw [←mul_pow]; norm_num
  have fj : f j = w j := by change σ*(σ*w j)=_; rw [←mul_assoc,sq,one_mul]
  have fj' : f (j+1) = -w (j+1) := by dsimp [f,σ]; rw [pow_succ]; linear_combination -w (j+1)*sq
  have fj'' : f (j+2) = w (j+2) := by
    dsimp [f,σ]; rw [pow_succ,pow_succ]; linear_combination w (j+2)*sq
  have gj : g j = -(w j*d j) := by
    dsimp [g]; simp only [sub_self,zero_add]; change -σ*(σ*w j*d j)=_; linear_combination -w j*d j*sq
  have gj' : g (j+1) = w (j+1)*(1+d (j+1)) := by
    dsimp [g,σ]; rw [pow_succ,Nat.cast_add,Nat.cast_one]; linear_combination w (j+1)*(1+d (j+1))*sq
  have abs_f (u : ℕ) : |f u|=w u := by simp [f,abs_mul,hσ,abs_of_nonneg (hw u)]
  have abs_g (u : ℕ) : |g u|=w u*|(u:ℝ)-j+d u| := by simp [g,abs_mul,hσ,abs_of_nonneg (hw u)]
  have relax (w₀ : ℝ) (hw₀ : 0≤w₀) (i : ℕ) :
      w₀*(33/200)*(11/200:ℝ)^i ≤ (w₀/6)*(1/18:ℝ)^i :=
    mul_le_mul (by linarith only [hw₀]) (pow_le_pow_left₀ (by norm_num) (by norm_num) i)
      (by positivity) (by positivity)
  have L (i : ℕ) (hi : i<j) : w (j-1-i) ≤ (w j/6)*(1/18:ℝ)^i :=
    (decayL i hi).trans (relax _ hA.le _)
  have R (i : ℕ) : w (i+(j+2)) ≤ (w (j+1)/6)*(1/18:ℝ)^i :=
    (decayR i).trans (relax _ hB.le _)
  have hf : HasSum f (σ*S) := H.mul_left σ
  have hg : HasSum g (-σ*T) := G.mul_left (-σ)
  have hL := geometric_head (j:=j) (f:=f) (L:=w j/6) (b:=1/18) (by positivity)
    (by norm_num) (by norm_num) (fun i hi => by rw [abs_f]; exact L i hi)
  have hR := geometric_tail (j+2) hf (b:=1/18) (R:=w (j+1)/6)
    (by norm_num) (by norm_num) (fun i => by rw [abs_f]; exact R i)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,fj,fj'] at hR
  have hR' := geometric_tail (j+3) hf (b:=1/18) (R:=w (j+1)/108)
    (by norm_num) (by norm_num) (fun i => by
      rw [abs_f]
      have h := R (i+1)
      rw [show i+1+(j+2)=i+(j+3) by omega,pow_succ] at h
      linarith only [h])
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,fj,fj',fj''] at hR'
  rw [abs_le] at hL hR hR'
  norm_num at hL hR hR'
  have sgn : (-1:ℝ)^(j+1) = -σ := by dsimp [σ]; rw [pow_succ]; ring
  rw [sgn]
  refine ⟨fun h => ?_,fun h => ?_,fun root => ?_⟩
  · change 0 < σ*S
    linarith only [hL.1,hR.1,h,hA]
  · linarith only [hL.2,hR.2,h,hB]
  have balanced : w j ≤ (103/84)*w (j+1) := by
    rw [root,mul_zero] at hR'
    linarith only [hL.1,hR'.1,hw (j+2)]
  have grow (i : ℕ) : 1+(i:ℝ) ≤ (2:ℝ)^i := by
    have h := one_add_mul_le_pow (a:=(1:ℝ)) (by norm_num) i
    norm_num at h
    linarith only [h]
  have grow' (i : ℕ) : 1+(i:ℝ)/2 ≤ (3/2:ℝ)^i := by
    have h := one_add_mul_le_pow (a:=(1/2:ℝ)) (by norm_num) i
    norm_num at h
    linarith only [h]
  have gL := geometric_head (j:=j) (f:=g) (L:=w j/6) (b:=1/9) (by positivity)
    (by norm_num) (by norm_num) (fun i hi => by
      let u := j-1-i
      have coord : (u:ℝ)-j = -((i:ℝ)+1) := by
        dsimp [u]; rw [Nat.cast_sub (by omega : i≤j-1),Nat.cast_sub (by omega : 1≤j),Nat.cast_one]; ring
      have ab := (hd u).2
      rw [coord,abs_neg,abs_of_nonneg (by positivity)] at ab
      have cut : |(u:ℝ)-j+d u| ≤ (2:ℝ)^i := by
        rw [coord,abs_le]
        constructor <;> linarith only [ab,grow i,(hd u).1,Nat.cast_nonneg (α:=ℝ) i]
      change |g u| ≤ _
      rw [abs_g]
      refine (mul_le_mul (L i hi) cut (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [show (1/9:ℝ)=(1/18)*2 by norm_num,mul_pow]
      ring)
  have gR := geometric_tail (j+2) hg (b:=1/12) (R:=2/5*w (j+1))
    (by norm_num) (by norm_num) (fun i => by
      let u := i+(j+2)
      have coord : (u:ℝ)-j = (i:ℝ)+2 := by dsimp [u]; push_cast; ring
      have ab := (hd u).2
      rw [coord,abs_of_nonneg (by positivity)] at ab
      have cut : |(u:ℝ)-j+d u| ≤ (12/5)*(3/2:ℝ)^i := by
        rw [coord,abs_le]
        constructor <;> linarith only [ab,grow' i,(hd u).1,Nat.cast_nonneg (α:=ℝ) i]
      change |g u| ≤ _
      rw [abs_g]
      refine (mul_le_mul (R i) cut (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [show (1/12:ℝ)=(1/18)*(3/2) by norm_num,mul_pow]
      ring)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,gj,gj'] at gR
  rw [abs_le] at gL gR
  norm_num at gL gR
  have dj := (hd j).2
  simp only [sub_self,abs_zero,zero_div,add_zero] at dj
  nlinarith only [gL.1,gR.1,balanced,hB,mul_le_mul_of_nonneg_left dj hA.le,
    mul_nonneg hB.le (hd (j+1)).1]

/-- The stronger endpoint imbalance needed for the one-charge error bound. -/
theorem occupancyWeight_bracket_ends_256 {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (hj : 0<j) :
    let lo := occupancyCenter n k j-2/5
    let hi := occupancyCenter n k j+2/5
    occupancyWeight n k (j+1) hi ≤ (25/36)*occupancyWeight n k j hi ∧
    occupancyWeight n k j lo ≤ (25/36)*occupancyWeight n k (j+1) lo := by
  dsimp only
  have e1 : 6/5 ≤ Real.exp (1/5:ℝ) := by linarith only [Real.add_one_le_exp (1/5:ℝ)]
  have e2 := (sq_le_sq₀ (by norm_num) (Real.exp_pos _).le).mpr e1
  rw [←Real.exp_nat_mul] at e2
  norm_num at e2
  have he : Real.exp (-(2/5:ℝ)) ≤ 25/36 := by
    rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [e2]
  constructor
  · rw [occupancyWeight_step hk hn h3 hj]
    rw [show occupancyCenter n k j-(occupancyCenter n k j+2/5) = -(2/5:ℝ) by ring]
    rw [mul_comm (25/36:ℝ)]
    exact mul_le_mul_of_nonneg_left he (occupancyWeight_nonneg hk hn h3 _ _)
  · rw [occupancyWeight_back hk hn h3 hj]
    rw [show occupancyCenter n k j-2/5-occupancyCenter n k j = -(2/5:ℝ) by ring]
    rw [mul_comm (25/36:ℝ)]
    exact mul_le_mul_of_nonneg_left he (occupancyWeight_nonneg hk hn h3 _ _)

end LongCycle.Series
