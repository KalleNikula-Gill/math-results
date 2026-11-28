import LongCycle.TailDifference

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

/-- Separate a two-term peak from an alternating series, using the same
geometric majorant on its finite left and infinite right tails. -/
theorem peak_remainder {f : ℕ → ℝ} {S L R : ℝ} {j : ℕ}
    (H : HasSum f S) (hL : 0≤L) (_hR : 0≤R)
    (left : ∀ i<j, |f (j-1-i)| ≤ L*(1/5:ℝ)^i)
    (right : ∀ i : ℕ, |f (i+(j+2))| ≤ R*(1/5:ℝ)^i) :
    |S-(f j+f (j+1))| ≤ (L+R)*(5/4) := by
  have g (t : ℝ) : HasSum (fun i : ℕ => t*(1/5:ℝ)^i) (t*(5/4)) := by
    convert (hasSum_geometric_of_lt_one (r:=(1/5:ℝ)) (by norm_num) (by norm_num)).mul_left t using 1
    ring
  have leftSum : |∑ i ∈ Finset.range j, f i| ≤ L*(5/4) := by
    calc
      _ ≤ ∑ i ∈ Finset.range j, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range j, |f (j-1-i)| := (Finset.sum_range_reflect (fun i => |f i|) j).symm
      _ ≤ ∑ i ∈ Finset.range j, L*(1/5:ℝ)^i := Finset.sum_le_sum (fun i hi => left i (Finset.mem_range.mp hi))
      _ ≤ _ := sum_le_hasSum _ (fun i _ => mul_nonneg hL (by positivity)) (g L)
  have tail := (hasSum_nat_add_iff' (j+2)).mpr H
  have tr : |S-∑ i ∈ Finset.range (j+2), f i| ≤ R*(5/4) := abs_le.mpr
    ⟨hasSum_le (fun i => (abs_le.mp (right i)).1) (g R).neg tail,
     hasSum_le (fun i => (abs_le.mp (right i)).2) tail (g R)⟩
  rw [Finset.sum_range_succ,Finset.sum_range_succ] at tr
  rw [abs_le] at tr leftSum ⊢
  constructor <;> linarith

/-- The endpoint and consecutive-row sign tests for a uniformly sharp
two-term peak. The consecutive-row sign holds everywhere in this bracket. -/
theorem sharp_peak_signs_tenth {w d : ℕ → ℝ} {j : ℕ} {S T : ℝ}
    (H : HasSum (fun u : ℕ => (-1:ℝ)^u * w u) S)
    (G : HasSum (fun u : ℕ => (-1:ℝ)^u * w u * ((u:ℝ)-j+d u)) T)
    (hw : ∀ u, 0≤w u) (hA : 0<w j) (hB : 0<w (j+1))
    (balanced : w j ≤ (5/3) * w (j+1))
    (decayL : ∀ i<j, w (j-1-i) ≤ w j / 10 * (1/10:ℝ)^i)
    (decayR : ∀ i : ℕ, w (i+(j+2)) ≤ w (j+1) / 10 * (1/10:ℝ)^i)
    (hd : ∀ u : ℕ, 0≤d u ∧ d u ≤ 1/4+|(u:ℝ)-j|/16) :
    (w (j+1) ≤ (5/7)*w j → 0 < (-1:ℝ)^j*S) ∧
    (w j ≤ (5/7)*w (j+1) → 0 < (-1:ℝ)^(j+1)*S) ∧
     0 < (-1:ℝ)^(j+1)*T := by
  let σ := (-1:ℝ)^j
  let f (u : ℕ) := σ*((-1:ℝ)^u*w u)
  let g (u : ℕ) := -σ*((-1:ℝ)^u*w u*((u:ℝ)-j+d u))
  have hσ : |σ|=1 := abs_neg_one_pow _
  have sq : σ*σ=1 := by dsimp [σ]; rw [←mul_pow]; norm_num
  have fj : f j = w j := by change σ*(σ*w j)=_; rw [←mul_assoc,sq,one_mul]
  have fj' : f (j+1) = -w (j+1) := by dsimp [f,σ]; rw [pow_succ]; linear_combination -w (j+1)*sq
  have gj : g j = -(w j*d j) := by dsimp [g]; simp only [sub_self,zero_add]; change -σ*(σ*w j*d j)=_; linear_combination -w j*d j*sq
  have gj' : g (j+1)=w (j+1)*(1+d (j+1)) := by
    dsimp [g,σ]; rw [pow_succ,Nat.cast_add,Nat.cast_one]; linear_combination w (j+1)*(1+d (j+1))*sq
  have abs_f (u : ℕ) : |f u|=w u := by simp [f,abs_mul,hσ,abs_of_nonneg (hw u)]
  have abs_g (u : ℕ) : |g u|=w u*|(u:ℝ)-j+d u| := by simp [g,abs_mul,hσ,abs_of_nonneg (hw u)]
  have rp (i : ℕ) : (1/10:ℝ)^i ≤ (1/5:ℝ)^i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have rhs := peak_remainder (j:=j) (H.mul_left σ)
    (L:=w j/10) (R:=w (j+1)/10) (by positivity) (by positivity)
    (fun i hi => (abs_f _ ▸ decayL i hi).trans (mul_le_mul_of_nonneg_left (rp i) (by positivity)))
    (fun i => (abs_f _ ▸ decayR i).trans (mul_le_mul_of_nonneg_left (rp i) (by positivity)))
  change |σ*S-(f j+f (j+1))|≤_ at rhs
  rw [fj,fj',abs_le] at rhs
  have grow (i : ℕ) : 1+(i:ℝ) ≤ (2:ℝ)^i := by
    have h := one_add_mul_le_pow (a:=(1:ℝ)) (by norm_num) i
    norm_num at h
    linarith
  have lhs := peak_remainder (j:=j) (G.mul_left (-σ))
    (L:=w j/10) (R:=w (j+1)/4) (by positivity) (by positivity)
    (fun i hi => by
      let u := j-1-i
      have coord : (u:ℝ)-j = -((i:ℝ)+1) := by
        dsimp [u]; rw [Nat.cast_sub (by omega : i≤j-1),Nat.cast_sub (by omega : 1≤j),Nat.cast_one]; ring
      have ab := (hd u).2
      rw [coord,abs_neg,abs_of_nonneg (by positivity)] at ab
      have cut : |(u:ℝ)-j+d u| ≤ (2:ℝ)^i := by
        rw [coord,abs_le]
        constructor <;> linarith [grow i,(hd u).1,Nat.cast_nonneg (α:=ℝ) i]
      change |g u| ≤ _
      rw [abs_g]
      refine (mul_le_mul (decayL i hi) cut (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [show (1/5:ℝ)=(1/10)*2 by norm_num,mul_pow]
      ring)
    (fun i => by
      let u := i+(j+2)
      have coord : (u:ℝ)-j = (i:ℝ)+2 := by dsimp [u]; push_cast; ring
      have ab := (hd u).2
      rw [coord,abs_of_nonneg (by positivity)] at ab
      have cut : |(u:ℝ)-j+d u| ≤ (5/2)*(2:ℝ)^i := by
        rw [coord,abs_le]
        constructor <;> linarith [grow i,(hd u).1,Nat.cast_nonneg (α:=ℝ) i]
      change |g u| ≤ _
      rw [abs_g]
      refine (mul_le_mul (decayR i) cut (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [show (1/5:ℝ)=(1/10)*2 by norm_num,mul_pow]
      ring)
  change |-σ*T-(g j+g (j+1))|≤_ at lhs
  rw [gj,gj',abs_le] at lhs
  have dj := (hd j).2
  simp only [sub_self,abs_zero,zero_div,add_zero] at dj
  have sgn : (-1:ℝ)^(j+1) = -σ := by dsimp [σ]; rw [pow_succ]; ring
  rw [sgn]
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · change 0 < σ*S; linarith
  · linarith
  · nlinarith only [lhs.1,balanced,hB,mul_le_mul_of_nonneg_left dj hA.le,
      mul_nonneg hB.le (hd (j+1)).1]

/-- A convenient sharper-geometric specialization. -/
theorem sharp_peak_signs {w d : ℕ → ℝ} {j : ℕ} {S T : ℝ}
    (H : HasSum (fun u : ℕ => (-1:ℝ)^u * w u) S)
    (G : HasSum (fun u : ℕ => (-1:ℝ)^u * w u * ((u:ℝ)-j+d u)) T)
    (hw : ∀ u, 0≤w u) (hA : 0<w j) (hB : 0<w (j+1))
    (balanced : w j ≤ (5/3) * w (j+1))
    (decayL : ∀ i<j, w (j-1-i) ≤ w j / 24 * (1/24:ℝ)^i)
    (decayR : ∀ i : ℕ, w (i+(j+2)) ≤ w (j+1) / 24 * (1/24:ℝ)^i)
    (hd : ∀ u : ℕ, 0≤d u ∧ d u ≤ 1/4+|(u:ℝ)-j|/16) :
    (w (j+1) ≤ (5/7)*w j → 0 < (-1:ℝ)^j*S) ∧
    (w j ≤ (5/7)*w (j+1) → 0 < (-1:ℝ)^(j+1)*S) ∧
     0 < (-1:ℝ)^(j+1)*T := by
  apply sharp_peak_signs_tenth H G hw hA hB balanced _ _ hd
  · intro i hi
    refine (decayL i hi).trans ?_
    exact mul_le_mul (by linarith [hw j]) (pow_le_pow_left₀ (by norm_num) (by norm_num) i)
      (by positivity) (by positivity)
  · intro i
    refine (decayR i).trans ?_
    exact mul_le_mul (by linarith [hw (j+1)]) (pow_le_pow_left₀ (by norm_num) (by norm_num) i)
      (by positivity) (by positivity)

end LongCycle.Series
