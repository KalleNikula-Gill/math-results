import LongCycle.TiltInteraction
import LongCycle.TiltedVariation

noncomputable section
namespace LongCycle.Tilt

/-- Analytic upper bound for all finite pole interactions in the large-ratio sector. -/
def maxInteraction (L : ℝ) : ℝ := (129/200)*(1+Real.log (2+(4/5)*Real.sqrt L))

private theorem exp_lower : (42/5 : ℝ) ≤ Real.exp (213/100) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 213/100) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]


private theorem endpoint {L p : ℝ} (hL : 64≤L) (hp : 0≤p) (hp' : p≤11) :
    L*Real.exp (p*maxInteraction L-L/2) ≤ 64*Real.exp (p*(129/200)*(1+213/100)-32) := by
  have lp : 0<L := by linarith only [hL]
  let c := 2+(4/5)*Real.sqrt L
  have cp : 0<c := by dsimp [c]; positivity
  have cs : c≤42/5+(L-64)/20 := by
    dsimp [c]
    nlinarith only [sq_nonneg (Real.sqrt L-8),Real.sq_sqrt lp.le]
  have logc := Real.log_le_sub_one_of_pos (div_pos cp (by norm_num : (0:ℝ)<42/5))
  rw [Real.log_div cp.ne' (by norm_num)] at logc
  have loge : Real.log (42/5) ≤ 213/100 := (Real.log_le_iff_le_exp (by norm_num)).mpr exp_lower
  have lb : Real.log c ≤ 213/100+(L-64)/168 := by linarith only [cs,logc,loge]
  have cap : (L-64)/64+p*maxInteraction L-L/2 ≤ p*(129/200)*(1+213/100)-32 := by
    unfold maxInteraction
    change _+p*((129/200)*(1+Real.log c))-L/2 ≤ _
    nlinarith only [hL, mul_le_mul_of_nonneg_left lb hp,
      mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hL)]
  have elt := Real.exp_le_exp.mpr cap
  rw [show (L-64)/64+p*maxInteraction L-L/2 =
    (L-64)/64+(p*maxInteraction L-L/2) by ring,Real.exp_add] at elt
  have low := Real.add_one_le_exp ((L-64)/64)
  have scale : L ≤ 64*Real.exp ((L-64)/64) := by linarith only [low]
  calc
    _ ≤ (64*Real.exp ((L-64)/64))*Real.exp (p*maxInteraction L-L/2) :=
      mul_le_mul_of_nonneg_right scale (Real.exp_pos _).le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left elt (by norm_num)

private theorem exp_inv_certificate {x y b : ℝ} (n : ℕ) (hb : 0<b) (hu : b ≤ Real.exp y)
    (hc : x ≤ -((n:ℝ)*y)) : Real.exp x ≤ (b^n)⁻¹ := by
  calc
    _ ≤ Real.exp (-((n:ℝ)*y)) := Real.exp_le_exp.mpr hc
    _ = (Real.exp y^n)⁻¹ := by rw [Real.exp_neg,Real.exp_nat_mul]
    _ ≤ _ := inv_anti₀ (pow_pos hb _) (pow_le_pow_left₀ hb.le hu n)

/-- Scalar bound at the original amplitude estimate. -/
theorem scalar_tilt {L : ℝ} (hL : 64≤L) :
    (907/1000)*(15/2)*(27/10)*L*Real.exp ((19/2)*maxInteraction L-L/2) < 1/250 := by
  have h := endpoint (p:=19/2) hL (by norm_num) (by norm_num)
  have hc := exp_inv_certificate (x:=19/2*(129/200)*(1+213/100)-32) 6 (by norm_num) exp_lower (by norm_num)
  rw [mul_assoc]
  calc
    _ ≤ (907/1000)*(15/2)*(27/10)*(64*((42/5)^6)⁻¹) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hc (by norm_num))) (by norm_num)
    _ < _ := by norm_num

/-- Scalar bound using the direct product estimate on the principal amplitude. -/
theorem scalar_product_tilt {L : ℝ} (hL : 64≤L) :
    (15/2)*(27/10)*L*Real.exp ((54/5)*maxInteraction L-L/2) < 63/1000 := by
  have h := endpoint (p:=54/5) hL (by norm_num) (by norm_num)
  have hlow := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at hlow
  have hl : (27/10:ℝ) ≤ Real.exp 1 := by linarith only [hlow]
  have hc := exp_inv_certificate (x:=54/5*(129/200)*(1+213/100)-32) 10 (by norm_num) hl (by norm_num)
  rw [mul_assoc]
  calc
    _ ≤ (15/2)*(27/10)*(64*((27/10)^10)⁻¹) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hc (by norm_num))) (by norm_num)
    _ < _ := by norm_num

private theorem factorial_lower {d : ℕ} (hd : 63≤d) :
    (10:ℕ)^8*(d+2)^3 ≤ d.factorial := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d h ih =>
    rw [Nat.factorial_succ]
    have h1 : (d+3)^3≤(d+1)*(d+2)^3 := by
      have bd : 3≤d := by omega
      nlinarith [Nat.zero_le (d^4),Nat.zero_le (d^3)]
    calc
      _ ≤ 10^8*((d+1)*(d+2)^3) := Nat.mul_le_mul_left _ h1
      _ = (d+1)*(10^8*(d+2)^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- The extra singleton term using the direct product estimate. -/
theorem singleton_scalar {L : ℝ} (hL : 64≤L) :
    (27/10)*(129/200)*Real.exp ((33/10)*maxInteraction L) /
      ((⌊L⌋₊-1).factorial:ℝ) < 1/1000000 := by
  let d := ⌊L⌋₊-1
  have Lp : 0<L := by linarith only [hL]
  have hfloor : 64≤⌊L⌋₊ := (Nat.le_floor_iff Lp.le).mpr (by exact_mod_cast hL)
  have hd : 63≤d := by dsimp [d]; omega
  have floor' : d+1=⌊L⌋₊ := by dsimp [d]; omega
  have up := Nat.lt_floor_add_one L
  rw [←floor'] at up
  push_cast at up
  have cmp : L^3 ≤ ((d:ℝ)+2)^3 := by
    have h : L≤(d:ℝ)+2 := by linarith only [up]
    exact pow_le_pow_left₀ Lp.le h 3
  have fac' : (10:ℝ)^8*((d:ℝ)+2)^3 ≤ d.factorial := by exact_mod_cast factorial_lower hd
  have fac : (10:ℝ)^8*L^3 ≤ d.factorial := fac'.trans' (mul_le_mul_of_nonneg_left cmp (by norm_num))
  let c := 2+(4/5)*Real.sqrt L
  have cp : 0<c := by dsimp [c]; positivity
  have cb : c≤L := by
    dsimp [c]
    nlinarith only [sq_nonneg (Real.sqrt L-8),Real.sq_sqrt Lp.le,hL]
  have logL := Real.log_le_log cp cb
  have pos : 0≤Real.log c := Real.log_nonneg (by dsimp [c]; linarith [Real.sqrt_nonneg L])
  have ex : (33/10)*maxInteraction L≤3+3*Real.log L := by
    unfold maxInteraction
    change (33/10)*((129/200)*(1+Real.log c))≤_
    linarith only [logL,pos]
  have ub : Real.exp (3+3*Real.log L) = (Real.exp 1)^3*L^3 := by
    rw [Real.exp_add,show (3:ℝ)*Real.log L=((3:ℕ):ℝ)*Real.log L by norm_num,Real.exp_nat_mul,
      Real.exp_log Lp,show (3:ℝ)=((3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  have ue := Real.exp_le_exp.mpr ex
  rw [ub] at ue
  have e1 : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (show (0:ℝ)≤1 by norm_num) (le_refl (1:ℝ)) (show 0<3 by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  have e3 : (Real.exp 1)^3 ≤ 27 := by
    calc
      _ ≤ (3:ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos 1).le e1 3
      _ = _ := by norm_num
  have eL := ue.trans (mul_le_mul_of_nonneg_right e3 (pow_nonneg Lp.le _))
  change _ / (d.factorial:ℝ)<_
  apply (div_lt_iff₀ (by exact_mod_cast Nat.factorial_pos d)).mpr
  linarith only [eL,fac,pow_pos Lp 3]

/-- One-degree loss in the tilted value bound. -/
theorem exp_degree_step {k : ℕ} (hk : 11≤k) : Real.exp (1/(2*(k:ℝ))) ≤ 21/20 := by
  have kr : (11:ℝ) ≤ k := by exact_mod_cast hk
  have gap : 1/(2*(k:ℝ))≤1/22 := one_div_le_one_div_of_le (by norm_num) (by linarith only [kr])
  have h := Real.exp_bound' (show (0:ℝ)≤1/22 by norm_num) (show 1/22≤(1:ℝ) by norm_num) (show 0<3 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact (Real.exp_le_exp.mpr gap).trans (by linarith only [h])

end LongCycle.Tilt

