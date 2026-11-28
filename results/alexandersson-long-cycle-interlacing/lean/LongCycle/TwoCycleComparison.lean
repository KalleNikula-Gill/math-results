import LongCycle.TwoCycleWindow

noncomputable section
namespace LongCycle.TwoCycle
open scoped BigOperators

/-- Half the pole power sum, expressed as a real polynomial evaluation. -/
def halfSingle (s : ℝ) (j : ℕ) : ℝ := (j:ℝ)*angularValue j j s/2

theorem pole_eq_halfSingle {s : ℝ} (hs : 0≤s) {j : ℕ} (hj : 3≤j) :
    polePowerSum s j = ((2*halfSingle s j:ℝ):ℂ) := by
  rw [←angular_single_cycle (k:=j) hj (le_refl j) (by omega) hs]
  simp [halfSingle]
  ring

def diagonalSum (k d : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d+1), weight k d i * (f (k+i) * g (k+(d-i)))

def assembled (k d : ℕ) (p : ℕ → ℝ) : ℝ := p (2*k+d) + 2*diagonalSum k d p p

def cubic (k d : ℕ) (p : ℕ→ℝ) := if d=k then 2*(p k)^3/(k:ℝ)^2 else 0

theorem angular_real_window_through_three {k d : ℕ} (hk : 3≤k) (hd : d≤k) {s : ℝ} (hs : 0≤s) :
    ((2*k+d:ℕ):ℝ)*angularValue (2*k+d) k s/2 = assembled k d (halfSingle s) + cubic k d (halfSingle s) := by
  have h := angular_window_through_three hk hd hs
  rw [pole_eq_halfSingle hs (by omega)] at h
  have hp (i : ℕ) : polePowerSum s (k+i) = ((2*halfSingle s (k+i):ℝ):ℂ) :=
    pole_eq_halfSingle hs (by omega)
  simp_rw [hp] at h
  have hh : ((2*k+d:ℕ):ℝ)*angularValue (2*k+d) k s =
      2*halfSingle s (2*k+d) +
      (∑ i ∈ Finset.range (d+1), weight k d i*(2*halfSingle s (k+i))*(2*halfSingle s (k+(d-i)))) + 2*cubic k d (halfSingle s) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_ofNat] at h ⊢
    rw [h]
    congr 1
    by_cases edge : d=k
    · simp [edge,cubic,pole_eq_halfSingle hs hk]
      ring
    · simp [cubic,edge]
  have h4 : (∑ i ∈ Finset.range (d+1), weight k d i*(2*halfSingle s (k+i))*(2*halfSingle s (k+(d-i)))) =
      4*diagonalSum k d (halfSingle s) (halfSingle s) := by
    rw [diagonalSum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hh,h4,assembled]
  ring

theorem angular_real_window {k d : ℕ} (hk : 3≤k) (hd : d<k) {s : ℝ} (hs : 0≤s) :
    ((2*k+d:ℕ):ℝ)*angularValue (2*k+d) k s/2 = assembled k d (halfSingle s) := by
  simpa [cubic,hd.ne] using angular_real_window_through_three hk hd.le hs

theorem diagonal_comm (k d : ℕ) (f g : ℕ → ℝ) : diagonalSum k d f g = diagonalSum k d g f := by
  unfold diagonalSum
  rw [←reflect_sum (fun i => weight k d i * (f (k+i)*g (k+(d-i)))) d]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [weight_reflect (by omega),show d-(d-i)=i by omega]
  ring

private theorem weighted_bound {k d : ℕ} {z : ℕ→ℝ} {M : ℝ} (hz : ∀ i, i≤d → |z i|≤M) :
    |∑ i ∈ Finset.range (d+1), weight k d i * z i| ≤ weightSum k d * M := by
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), |weight k d i * z i| := Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ i ∈ Finset.range (d+1), weight k d i * M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (weight_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (hz _ (by have := Finset.mem_range.mp hi; omega)) (weight_nonneg ..)
    _ = _ := (Finset.sum_mul ..).symm

private theorem product_approx {x y v w e f : ℝ} (hx : |x-v|≤e) (hy : |y-w|≤f)
    (hv : |v|≤1) (hw : |w|≤1) : |x*y-v*w|≤ e+f+e*f := by
  have he := (abs_nonneg _).trans hx
  have hf := (abs_nonneg _).trans hy
  have h₁ := mul_le_mul hx hw (abs_nonneg _) he
  have h₂ := mul_le_mul hv hy (abs_nonneg _) zero_le_one
  have h₃ := mul_le_mul hx hy (abs_nonneg _) he
  rw [show x*y-v*w=(x-v)*w+v*(y-w)+(x-v)*(y-w) by ring]
  calc
    _ ≤ |(x-v)*w|+|v*(y-w)|+|(x-v)*(y-w)| :=
      (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ _ := by simp only [abs_mul]; linarith

private theorem diagonal_approx {k d : ℕ} {p q c v : ℕ→ℝ} {e f : ℝ}
    (hp : ∀ j, k≤j → |p j-c j|≤e) (hq : ∀ j, k≤j → |q j-v j|≤f)
    (hc : ∀ j, |c j|≤1) (hv : ∀ j, |v j|≤1) :
    |diagonalSum k d p q - diagonalSum k d c v| ≤ weightSum k d * (e+f+e*f) := by
  unfold diagonalSum
  rw [← Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  apply weighted_bound
  intro i _
  exact product_approx (hp _ (by omega)) (hq _ (by omega)) (hc _) (hv _)

def cosRow (θ : ℝ) (j : ℕ) := Real.cos ((j:ℝ)*θ)
def negSinRow (θ : ℝ) (j : ℕ) := -Real.sin ((j:ℝ)*θ)

private theorem angles_add (θ : ℝ) {k d i : ℕ} (hi : i≤d) :
    ((k+i:ℕ):ℝ)*θ+((k+(d-i):ℕ):ℝ)*θ=((2*k+d:ℕ):ℝ)*θ := by
  rw [←add_mul,←Nat.cast_add,show k+i+(k+(d-i))=2*k+d by omega]

theorem principal_value (k d : ℕ) (θ : ℝ) :
    |2*diagonalSum k d (cosRow θ) (cosRow θ)-weightSum k d*cosRow θ (2*k+d)| ≤ weightSum k d := by
  let z (i : ℕ) := Real.cos (((k+i:ℕ):ℝ)*θ-((k+(d-i):ℕ):ℝ)*θ)
  have eq : 2*diagonalSum k d (cosRow θ) (cosRow θ)-weightSum k d*cosRow θ (2*k+d) =
      ∑ i ∈ Finset.range (d+1), weight k d i*z i := by
    simp only [diagonalSum,weightSum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have ha := angles_add θ (k:=k) (d:=d) (i:=i) (by have := Finset.mem_range.mp hi; omega)
    simp only [cosRow,z,←ha,Real.cos_add,Real.cos_sub]
    ring
  rw [eq]
  simpa using weighted_bound (k:=k) (d:=d) (M:=1) (z:=z) (fun i _ => Real.abs_cos_le_one _)

/-- The unwanted sine terms cancel under exchange of the two cycle lengths. -/
theorem principal_difference (k d : ℕ) (θ : ℝ) :
    2*diagonalSum k d (cosRow θ) (negSinRow θ) = weightSum k d * negSinRow θ (2*k+d) := by
  rw [two_mul,diagonal_comm k d (cosRow θ) (negSinRow θ)]
  conv_lhs => rhs; rw [diagonal_comm]
  simp only [diagonalSum,weightSum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have ha := angles_add θ (k:=k) (d:=d) (i:=i) (by have := Finset.mem_range.mp hi; omega)
  simp only [cosRow,negSinRow,←ha,Real.sin_add]
  ring

def step (θ : ℝ) (p : ℕ→ℝ) (j : ℕ) := (p (j+1) - Real.cos θ * p j)/Real.sin θ

/-- The signed contribution of both the changed weights and the new right endpoint. -/
def jump (k d : ℕ) (p : ℕ→ℝ) :=
  diagonalSum k (d+1) p p - diagonalSum k d p (fun j => p (j+1))

theorem jump_bound {k d : ℕ} (hk : 0<k) {p : ℕ→ℝ} {H : ℝ}
    (hp : ∀ j, k≤j → |p j|≤H) :
    |jump k d p| ≤ H^2/(k:ℝ) := by
  let new := weight k (d+1)
  let old := weight k d
  let z (i : ℕ) := p (k+i)*p (k+((d+1)-i))
  let endpoint := new (d+1)*z (d+1)
  have he : jump k d p = (∑ i ∈ Finset.range (d+1), (new i-old i)*z i) + endpoint := by
    simp only [jump,diagonalSum,Finset.sum_range_succ (f:=fun i =>
      weight k (d+1) i * (p (k+i)*p (k+((d+1)-i)))) (d+1)]
    dsimp only [new,old,z,endpoint]
    rw [add_sub_right_comm]
    congr 1
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show k+((d+1)-i)=k+(d-i)+1 by have := Finset.mem_range.mp hi; omega]
    ring
  have hz (i : ℕ) : |z i|≤H^2 := by
    dsimp only [z]
    rw [abs_mul,pow_two]
    exact mul_le_mul (hp _ (by omega)) (hp _ (by omega)) (abs_nonneg _)
      ((abs_nonneg _).trans (hp k le_rfl))
  have hdiff (i : ℕ) (hi : i≤d) : 0 ≤ old i-new i := sub_nonneg.mpr (weight_decreases hk hi)
  have hb : |∑ i ∈ Finset.range (d+1), (new i-old i)*z i| ≤
      (∑ i ∈ Finset.range (d+1), (old i-new i))*H^2 := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have h := hdiff i (by have := Finset.mem_range.mp hi; omega)
    rw [abs_mul,abs_of_nonpos (show new i-old i≤0 by linarith),neg_sub]
    exact mul_le_mul_of_nonneg_left (hz i) h
  have hend : |endpoint|≤new (d+1)*H^2 := by
    dsimp only [endpoint]
    rw [abs_mul,abs_of_nonneg (weight_nonneg ..)]
    exact mul_le_mul_of_nonneg_left (hz _) (weight_nonneg ..)
  rw [he]
  apply (abs_add_le ..).trans ((add_le_add hb hend).trans ?_)
  change (∑ i ∈ Finset.range (d+1), (weight k d i-weight k (d+1) i))*H^2+weight k (d+1) (d+1)*H^2≤_
  rw [←add_mul,weight_variation]
  apply le_of_eq; ring


private theorem step_assembled (k d : ℕ) (p : ℕ→ℝ) {θ : ℝ} (hs : 0<Real.sin θ) :
    step θ (fun a => assembled k a p) d = step θ p (2*k+d) +
      2*diagonalSum k d p (step θ p) + 2*jump k d p/Real.sin θ := by
  have eq : diagonalSum k d p (step θ p)*Real.sin θ =
      diagonalSum k d p (fun j => p (j+1))-Real.cos θ*diagonalSum k d p p := by
    simp only [diagonalSum,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold step
    field_simp [hs.ne']
  dsimp only [step,assembled,jump]
  rw [show 2*k+(d+1)=2*k+d+1 by omega]
  change (_-Real.cos θ*_)/Real.sin θ = _ + 2*diagonalSum k d p (step θ p) + _
  field_simp [hs.ne']
  linear_combination -2*eq

private theorem abs_three_add (x y z : ℝ) : |x+y+z| ≤ |x|+|y|+|z| :=
  (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)

/-- Error control for both successive rows. The hypotheses bound individual
single-cycle pole sums and their one-step differences. -/
theorem assembled_errors {k d : ℕ} (hk : 0<k) {θ e f : ℝ} {p : ℕ→ℝ}
    (hs : 0<Real.sin θ)
    (hv : ∀ j, k≤j → |p j-cosRow θ j| ≤ e)
    (hw : ∀ j, k≤j → |step θ p j-negSinRow θ j| ≤ f)
    (hV : |p (2*k+d)-cosRow θ (2*k+d)| ≤ e^2)
    (hW : |step θ p (2*k+d)-negSinRow θ (2*k+d)| ≤ e*f) :
    let A := weightSum k d
    |assembled k d p - (1+A)*cosRow θ (2*k+d)| ≤ e^2+A*(1+2*(2*e+e^2)) ∧
    |step θ (fun a => assembled k a p) d - (1+A)*negSinRow θ (2*k+d)| ≤
      e*f+2*A*(e+f+e*f)+2*(1+e)^2/((k:ℝ)*Real.sin θ) := by
  let C := cosRow θ
  let V := negSinRow θ
  let A := weightSum k d
  let n := 2*k+d
  have cb (j : ℕ) : |C j| ≤ 1 := Real.abs_cos_le_one _
  have vb (j : ℕ) : |V j| ≤ 1 := by dsimp [V,negSinRow]; rw [abs_neg]; exact Real.abs_sin_le_one _
  have pm (j : ℕ) (hj : k≤j) : |p j|≤1+e := by
    calc
      _ = |(p j-C j)+C j| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (by linarith only [hv j hj,cb j])
  have pv := principal_value k d θ
  have pd := principal_difference k d θ
  have bv := diagonal_approx (d:=d) hv hv cb cb
  have bd := diagonal_approx (d:=d) hv hw cb vb
  have bj := jump_bound (d:=d) hk pm
  have htwo : |(2:ℝ)|=2 := by norm_num
  have evalEq : assembled k d p - (1+A)*C n = (p n-C n) +
      2*(diagonalSum k d p p - diagonalSum k d C C) + (2*diagonalSum k d C C-A*C n) := by
    dsimp [assembled,A,C,n]
    ring
  have diffEq : step θ (fun a => assembled k a p) d-(1+A)*V n = (step θ p n-V n) +
      2*(diagonalSum k d p (step θ p)-diagonalSum k d C V)+2*jump k d p/Real.sin θ := by
    rw [step_assembled k d p hs]
    change 2*diagonalSum k d C V=A*V n at pd
    linear_combination pd
  constructor
  · rw [evalEq]
    apply (abs_three_add ..).trans
    rw [abs_mul,htwo]
    change |p n-C n| + 2*|diagonalSum k d p p-diagonalSum k d C C| +
      |2*diagonalSum k d C C-A*C n| ≤ _
    change |p n-C n|≤e^2 at hV
    change |diagonalSum k d p p-diagonalSum k d C C|≤A*(e+e+e*e) at bv
    change |2*diagonalSum k d C C-A*C n| ≤ A at pv
    change _≤e^2+A*(1+2*(2*e+e^2))
    nlinarith only [hV,bv,pv]
  · rw [diffEq]
    apply (abs_three_add ..).trans
    have ht : |2*jump k d p/Real.sin θ| ≤ 2*(1+e)^2/((k:ℝ)*Real.sin θ) := by
      rw [abs_div,abs_mul,htwo,abs_of_pos hs]
      calc
        _ ≤ (2*((1+e)^2/(k:ℝ)))/Real.sin θ := div_le_div_of_nonneg_right (by linarith only [bj]) hs.le
        _ = _ := by ring
    rw [abs_mul,htwo]
    change |step θ p n-V n|≤e*f at hW
    change |diagonalSum k d p (step θ p)-diagonalSum k d C V|≤A*(e+f+e*f) at bd
    change |step θ p n-V n| + 2*|diagonalSum k d p (step θ p)-diagonalSum k d C V| +
      |2*jump k d p/Real.sin θ|≤e*f+2*A*(e+f+e*f)+2*(1+e)^2/((k:ℝ)*Real.sin θ)
    nlinarith only [ht,hW,bd]

/-- Numerical margins preserving both signs for the two-cycle window.
Only rational arithmetic enters this last step of the estimates. -/
theorem assembled_comparison {k d : ℕ} (hk : 5≤k) (hd : d<k) {θ : ℝ} {p : ℕ→ℝ}
    (hs : 0<Real.sin θ)
    (hscale : 1/((k:ℝ)*Real.sin θ) ≤ 18/125)
    (hv : ∀ j, k≤j → |p j-cosRow θ j| ≤ 3/25)
    (hw : ∀ j, k≤j → |step θ p j-negSinRow θ j| ≤ 37/100)
    (hV : |p (2*k+d)-cosRow θ (2*k+d)| ≤ (3/25)^2)
    (hW : |step θ p (2*k+d)-negSinRow θ (2*k+d)| ≤ (3/25)*(37/100)) :
    let H := 1+weightSum k d
    |assembled k d p/H-cosRow θ (2*k+d)| ≤ 17/25 ∧
    |step θ (fun a => assembled k a p) d/H-negSinRow θ (2*k+d)| ≤ 71/100 := by
  have ⟨av,aw⟩ := assembled_errors (by omega : 0<k) hs hv hw hV hW
  let A := weightSum k d
  let H := 1+A
  have hA : A≤4/5 := weightSum_bound hk hd
  have ha : 0≤A := Finset.sum_nonneg (fun i _ => weight_nonneg k d i)
  have hH : 0<H := by dsimp [H]; linarith
  have normbound {v z y : ℝ} (h : |v-H*z| ≤ y*H) : |v/H-z|≤y := by
    rw [show v/H-z=(v-H*z)/H by field_simp [hH.ne'],abs_div,abs_of_pos hH]
    exact (div_le_iff₀ hH).2 h
  constructor
  · apply normbound
    refine av.trans ?_
    change (3/25)^2+A*(1+2*(2*(3/25)+(3/25)^2)) ≤ (17/25)*H
    dsimp [H]; linarith only [hA]
  · apply normbound
    refine aw.trans ?_
    rw [show 2*(1+(3/25:ℝ))^2/((k:ℝ)*Real.sin θ) =
      (2*(1+(3/25:ℝ))^2)*(1/((k:ℝ)*Real.sin θ)) by ring]
    dsimp [H,A] at *
    linarith only [hscale,hA]

end LongCycle.TwoCycle
