import LongCycle.OccupancyDeficit
import LongCycle.PowerBrackets
import LongCycle.SharpPeak

noncomputable section
namespace LongCycle.Series
open Filter

/-- The two endpoint signs and the stronger consecutive-row sign throughout
the bracket centered at n log(1+1/j). -/
def RawOuterSigns (n k j : ℕ) : Prop :=
  let z := powerCenter n j
  0 < (-1:ℝ)^j*scaledValue n k (z+2/5) ∧
  0 < (-1:ℝ)^(j+1)*scaledValue n k (z-2/5) ∧
  ∀ s ∈ Set.Icc (z-2/5) (z+2/5),
    0 < (-1:ℝ)^(j+1)*(scaledValue (n+1) k s-(j:ℝ)*scaledValue n k s)

private theorem occupancy_times_increment {n k : ℕ} (hk : 2≤k) (hn : k≤n) (u : ℕ) :
    occupancy n k u*relativeIncrement n k u ≤ u := by
  by_cases uz : u=0
  · subst u; simp [relativeIncrement]
  have up : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have qp := (one_div_pos.mpr up).trans_le (occupancy_lower (u:=u) hk hn (by omega))
  rw [relativeIncrement,show occupancy n k u*((u:ℝ)*(occupancy (n+1) k u-occupancy n k u)/occupancy n k u) =
    (u:ℝ)*(occupancy (n+1) k u-occupancy n k u) by field_simp]
  have hi := occupancy_upper k hk u (n+1)
  have lo := occupancy_nonnegative (n:=n) (u:=u) hk
  nlinarith only [mul_le_mul_of_nonneg_left hi up.le,mul_nonneg up.le lo]

/-- A local control on occupancy through twice the peak index suffices to
control the two complete infinite series. Beyond that local region the term
u can be absorbed in 2(u−j). -/
theorem raw_outer_from_occupancy {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (hj : 0<j)
    (size : 4*((j:ℝ)+1)^2 ≤ n)
    (control : ∀ u : ℕ, 0<u → u≤2*(j+1) →
      1-occupancy n k u < 1/10 ∧ relativeIncrement n k u < 1/10) : RawOuterSigns n k j := by
  let q := occupancy n k
  let d := relativeIncrement n k
  let z := powerCenter n j
  let σ := (-1:ℝ)^j
  let I := Set.Icc (z-2/5) (z+2/5)
  have qn (u : ℕ) : 0≤q u := occupancy_nonnegative hk
  have qu (u : ℕ) : q u≤1 := occupancy_upper k hk u n
  have qd (u : ℕ) : q u*d u ≤ u := occupancy_times_increment hk hn u
  have dn (u : ℕ) : 0≤d u := by
    by_cases zz : u=0
    · subst u; simp [d,relativeIncrement]
    exact increment_nonnegative hk (by omega) (by omega)
  have low (u : ℕ) (up : 0<u) (uu : u≤2*(j+1)) : 9/10≤q u := by
    change 9/10≤occupancy n k u
    linarith [(control u up uu).1]
  have ss : σ*σ=1 := by dsimp [σ]; rw [←mul_pow]; norm_num
  have ab : |σ|=1 := abs_neg_one_pow _
  have sign : (-1:ℝ)^(j+1) = -σ := by dsimp [σ]; rw [pow_succ]; ring
  have ep (s : ℝ) (hs : s∈I) :
      (powerWeight n (j+1) s≤5/7*powerWeight n j s → 0<σ*scaledValue n k s) ∧
      (powerWeight n j s≤5/7*powerWeight n (j+1) s → 0< -σ*scaledValue n k s) ∧
      0< -σ*(scaledValue (n+1) k s-(j:ℝ)*scaledValue n k s) := by
    have sp : 0<s := by
      have above := powerCenter_above_cutoff hj size
      change ((n:ℝ)+1)/((j:ℝ)+1)+2/5 < z at above
      have bg : (0:ℝ)≤((n:ℝ)+1)/((j:ℝ)+1) := by positivity
      linarith [hs.1]
    let w := fun u => powerWeight n u s
    let A := w j
    let B := w (j+1)
    let f (u : ℕ) := σ*((-1:ℝ)^u*w u*q u)
    let g (u : ℕ) := -σ*((-1:ℝ)^u*w u*q u*((u:ℝ)-j+d u))
    have wn (u : ℕ) : 0≤w u := powerWeight_nonneg _ _ _
    have Ap : 0<A := powerWeight_pos _ _ hj _
    have Bp : 0<B := powerWeight_pos _ _ (by omega) _
    have H : HasSum f (σ*scaledValue n k s) := by
      apply ((tail_expansion (n:=n) (k:=k) hk (by omega) sp).mul_left σ).congr_fun
      intro u; dsimp [f,w,q,powerWeight]; ring
    have G : HasSum g (-σ*(scaledValue (n+1) k s-(j:ℝ)*scaledValue n k s)) := by
      apply ((shifted_tail hk hn sp (j:ℝ)).mul_left (-σ)).congr_fun
      intro u; dsimp [g,w,q,d,powerWeight,mass]; ring
    have fj : f j=A*q j := by change σ*(σ*A*q j)=_; linear_combination A*q j*ss
    have fb : f (j+1)=-(B*q (j+1)) := by dsimp [f,σ,A,B]; rw [pow_succ]; linear_combination -w (j+1)*q (j+1)*ss
    have gj : g j= -A*q j*d j := by
      dsimp [g]; simp only [sub_self,zero_add]
      change -σ*(σ*A*q j*d j)=_; linear_combination -A*q j*d j*ss
    have gb : g (j+1)=B*q (j+1)*(1+d (j+1)) := by
      dsimp [g,σ,A,B]; rw [pow_succ,Nat.cast_add,Nat.cast_one]; linear_combination w (j+1)*q (j+1)*(1+d (j+1))*ss
    have absf (u : ℕ) : |f u|≤w u := by
      simp only [f,abs_mul,ab,abs_neg_one_pow,one_mul,abs_of_nonneg (wn _),abs_of_nonneg (qn _)]
      exact mul_le_of_le_one_right (wn _) (qu _)
    have absg (u : ℕ) : |g u|=w u*(q u*abs ((u:ℝ)-j+d u)) := by
      simp [g,abs_mul,ab,abs_of_nonneg (wn _),abs_of_nonneg (qn _),mul_assoc]
    obtain ⟨left,right⟩ := powerWeight_tails hj size hs
    have fbd {u i : ℕ} {P : ℝ} (pp : 0≤P) (wt : w u≤P/24*(1/24:ℝ)^i) :
        |f u| ≤ P/24*(1/5:ℝ)^i := (absf u).trans (wt.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) i) (by positivity)))
    have err := peak_remainder H (L:=A/24) (R:=B/24) (by positivity) (by positivity)
      (fun i hi => fbd Ap.le (left i hi)) (fun i => fbd Bp.le (right i))
    rw [fj,fb,abs_le] at err
    have grow (i : ℕ) : 1+(i:ℝ)≤(2:ℝ)^i := by
      have h := one_add_mul_le_pow (a:=(1:ℝ)) (by norm_num) i
      norm_num at h; linarith
    have prod {u i : ℕ} {P C : ℝ} (pp : 0≤P) (cc : 0≤C)
        (wt : w u≤P/24*(1/24:ℝ)^i) (hcoef : q u*abs ((u:ℝ)-j+d u) ≤ C*2^i) :
        |g u| ≤ (P*C/24)*(1/5:ℝ)^i := by
      rw [absg]
      calc
        _ ≤ (P/24*(1/24:ℝ)^i)*(C*2^i) := mul_le_mul wt hcoef (mul_nonneg (qn _) (abs_nonneg _)) (by positivity)
        _ = (P*C/24)*(1/12:ℝ)^i := by rw [show (1/12:ℝ)=(1/24)*2 by norm_num,mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    have Lbd (i : ℕ) (hi : i<j) : |g (j-1-i)| ≤ (A*1/24)*(1/5:ℝ)^i := by
      let u := j-1-i
      apply prod Ap.le (by norm_num) (left i hi)
      have co : (u:ℝ)-j = -((i:ℝ)+1) := by
        dsimp [u]; rw [Nat.cast_sub (by omega : i≤j-1),Nat.cast_sub (by omega : 1≤j),Nat.cast_one]; ring
      have dsmall : d u ≤ 1/10 := by
        by_cases zz : u=0
        · rw [zz]; simp [d,relativeIncrement]
        exact (control u (by omega) (by dsimp [u]; omega)).2.le
      have ww : abs ((u:ℝ)-j+d u) ≤ (2:ℝ)^i := by
        rw [co,abs_le]; constructor <;> linarith [dn u,grow i,Nat.cast_nonneg (α:=ℝ) i]
      exact (mul_le_of_le_one_left (abs_nonneg _) (qu u)).trans (by simpa using ww)
    have Rbd (i : ℕ) : |g (i+(j+2))| ≤ (B*6/24)*(1/5:ℝ)^i := by
      let u := i+(j+2)
      apply prod Bp.le (by norm_num) (right i)
      have co : (u:ℝ)-j = (i:ℝ)+2 := by dsimp [u]; push_cast; ring
      have sig : 0≤(u:ℝ)-j+d u := by rw [co]; linarith [dn u,Nat.cast_nonneg (α:=ℝ) i]
      rw [abs_of_nonneg sig]
      by_cases near : u≤2*(j+1)
      · have dd := (control u (by dsimp [u]; omega) near).2
        change d u < 1/10 at dd
        refine (mul_le_of_le_one_left sig (qu u)).trans ?_
        rw [co]; linarith [grow i,Nat.cast_nonneg (α:=ℝ) i]
      · have far : (u:ℝ)≤2*((u:ℝ)-j) := by
          rw [←Nat.cast_sub (show j≤u by dsimp [u]; omega)]
          exact_mod_cast (show u≤2*(u-j) by dsimp [u] at *; omega)
        rw [mul_add]
        have b₀ : 0≤(u:ℝ)-j := by rw [co]; positivity
        have h := mul_le_of_le_one_left b₀ (qu u)
        nlinarith only [h,qd u,far,co,grow i,Nat.cast_nonneg (α:=ℝ) i]
    have ed := peak_remainder G (L:=A*1/24) (R:=B*6/24) (by positivity) (by positivity) Lbd Rbd
    rw [gj,gb,abs_le] at ed
    have a₀ := mul_le_mul_of_nonneg_left (low j hj (by omega)) Ap.le
    have b₀ := mul_le_mul_of_nonneg_left (low (j+1) (by omega) (by omega)) Bp.le
    have a₁ := mul_le_of_le_one_right Ap.le (qu j)
    have b₁ := mul_le_of_le_one_right Bp.le (qu (j+1))
    have balance : A≤(5/3)*B := by
      have h := (Real.exp_le_exp.mpr (show s-z≤2/5 by linarith [hs.2])).trans exp_bracket_width.2
      calc
        _ = _ := powerWeight_back n hj s
        _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left h Bp.le
    have dd := (control j hj (by omega)).2
    change d j < 1/10 at dd
    have small := mul_le_mul a₁ dd.le (dn j) Ap.le
    have pos := mul_nonneg (mul_nonneg Bp.le (qn (j+1))) (dn (j+1))
    refine ⟨fun h => ?_,fun h => ?_,?_⟩
    · change B≤5/7*A at h; linarith
    · change A≤5/7*B at h; linarith
    · nlinarith only [ed.1,small,pos,Ap,Bp,balance,b₀]
  have e : Real.exp (-(2/5:ℝ)) ≤ 5/7 := by
    rw [Real.exp_neg,←one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [exp_bracket_width.1])
  have lowS : z-2/5 ∈ I := ⟨le_rfl,by linarith⟩
  have hiS : z+2/5 ∈ I := ⟨by linarith,le_rfl⟩
  unfold RawOuterSigns
  rw [sign]
  refine ⟨(ep _ hiS).1 ?_,(ep _ lowS).2.1 ?_,fun s hs => (ep s hs).2.2⟩
  · calc
      _ = _ := powerWeight_step n hj (z+2/5)
      _ ≤ _ := by
        rw [show powerCenter n j-(z+2/5)=-(2/5) by dsimp [z]; ring]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left e (powerWeight_nonneg n j _)
  · calc
      _ = _ := powerWeight_back n hj (z-2/5)
      _ ≤ _ := by
        rw [show z-2/5-powerCenter n j=-(2/5) by dsimp [z]; ring]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left e (powerWeight_nonneg n (j+1) _)

/-- Uniform in both moving parameters: every small-threshold bracket
through j≤5√n/12 has the prescribed signs once n is sufficiently large. -/
theorem moving_raw_outer_brackets :
    ∀ᶠ n : ℕ in atTop, ∀ k j : ℕ, 2≤k → k≤n → (k:ℝ)≤Real.sqrt n/4 →
      0<j → (j:ℝ)≤(5/12)*Real.sqrt n → RawOuterSigns n k j := by
  filter_upwards [moving_occupancy_control 1 (1/10) (by norm_num) (by norm_num),
    eventually_ge_atTop 256] with n occ big
  intro k j hk kn small hj jc
  have sz := powerWeight_cutoff_size (m:=n) (j:=j) big (jc.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : (n:ℝ)≤n+1)) (by norm_num)))
  apply raw_outer_from_occupancy hk kn hj sz
  intro u up uu
  have rn : (0:ℝ)≤n := Nat.cast_nonneg _
  have sq : (16:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) rn).mpr (by exact_mod_cast big)
  have ur : (u:ℝ) ≤ 2*((j:ℝ)+1) := by exact_mod_cast uu
  apply occ k u hk kn up
  · linarith
  · simpa using small

theorem fixed_raw_outer_brackets (k : ℕ) (hk : 2≤k) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 0<j →
      (j:ℝ)≤(5/12)*Real.sqrt n → RawOuterSigns n k j := by
  filter_upwards [moving_raw_outer_brackets,eventually_ge_atTop k,eventually_ge_atTop ((4*k)^2)] with n raw kn big
  intro j hj jc
  apply raw k j hk kn _ hj jc
  have sq : (4*(k:ℝ))^2 ≤ n := by exact_mod_cast big
  have rt := (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr sq
  linarith

/-- The four outer hypotheses used by the positive-root and phase assembly.
The common cutoff is n/J. -/
def RawOuterRange (n k J : ℕ) : Prop :=
  let z := powerCenter n
  (∀ j : ℕ, 1≤j → j<J → (n:ℝ)/J ≤ z j-2/5 ∧ z j-2/5<z j+2/5) ∧
  (∀ j : ℕ, 1≤j → j+1<J → z (j+1)+2/5 ≤ z j-2/5) ∧
  (∀ j : ℕ, 1≤j → j<J → scaledValue n k (z j-2/5)*scaledValue n k (z j+2/5)<0) ∧
  ∀ j : ℕ, 1≤j → j<J → ∀ s ∈ Set.Ioo (z j-2/5) (z j+2/5), scaledValue n k s=0 →
    0<(-1:ℝ)^(j+1)*scaledValue (n+1) k s

theorem raw_outer_range_at_indices {n k : ℕ} (hn : 256≤n) {c : ℝ} (hc : 12/5≤c)
    (H : ∀ j : ℕ, 0<j → j<⌈Real.sqrt n/c⌉₊ → RawOuterSigns n k j) :
    RawOuterRange n k ⌈Real.sqrt n/c⌉₊ := by
  let J := ⌈Real.sqrt n/c⌉₊
  have cut (j : ℕ) (hj : j<J) : (j:ℝ)≤(5/12)*Real.sqrt n := by
    have hh := Nat.lt_ceil.mp hj
    have dd := div_le_div_of_nonneg_left (Real.sqrt_nonneg (n:ℝ)) (by norm_num : (0:ℝ)<12/5) hc
    linarith
  have size (j : ℕ) (hj : j<J) : 4*((j:ℝ)+1)^2≤n :=
    powerWeight_cutoff_size hn ((cut j hj).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : (n:ℝ)≤n+1)) (by norm_num)))
  refine ⟨?_,?_,?_,?_⟩
  · intro j hp hj
    have bound := powerCenter_above_cutoff hp (size j hj)
    have jj : (j:ℝ)+1≤J := by exact_mod_cast (show j+1≤J from hj)
    have adj := div_le_div_of_nonneg_left (Nat.cast_nonneg n : (0:ℝ)≤n)
      (by positivity : (0:ℝ)<(j:ℝ)+1) jj
    have lo := div_le_div_of_nonneg_right (a:=(n:ℝ)) (b:=(n:ℝ)+1) (by linarith) (show 0≤(j:ℝ)+1 by positivity)
    exact ⟨by change (n:ℝ)/J ≤ powerCenter n j-2/5; linarith,by linarith⟩
  · intro j hp hj
    have bound := powerCenter_gap n hp
    have four := (le_div_iff₀ (sq_pos_of_pos (show 0<(j:ℝ)+1 by positivity))).mpr (size j (by omega))
    linarith
  · intro j hp hj
    obtain ⟨a,b,_⟩ := H j hp hj
    have both := mul_pos b a
    rw [mul_mul_mul_comm,←pow_add,show j+1+j=1+2*j by omega,pow_add,pow_mul] at both
    norm_num at both
    exact both
  · intro j hp hj s hs hz
    have inc := (H j hp hj).2.2 s ⟨hs.1.le,hs.2.le⟩
    simpa only [hz,mul_zero,sub_zero] using inc

theorem raw_outer_range_of_signs {n k : ℕ} (hn : 256≤n) {c : ℝ} (hc : 12/5≤c)
    (H : ∀ j : ℕ, 0<j → (j:ℝ)≤(5/12)*Real.sqrt n → RawOuterSigns n k j) :
    RawOuterRange n k ⌈Real.sqrt n/c⌉₊ := by
  apply raw_outer_range_at_indices hn hc
  intro j pos idx
  exact H j pos ((Nat.lt_ceil.mp idx).le.trans (by
    have h := div_le_div_of_nonneg_left (Real.sqrt_nonneg (n:ℝ)) (by norm_num : (0:ℝ)<12/5) hc
    linarith))

/-- All outer hypotheses, with moving cutoff and uniformity in k, in the
form needed to combine with a middle comparison. -/
theorem moving_raw_outer_range :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2≤k → k≤n → (k:ℝ)≤Real.sqrt n/4 →
      ∀ c : ℝ, 12/5≤c → RawOuterRange n k ⌈Real.sqrt n/c⌉₊ := by
  filter_upwards [moving_raw_outer_brackets,eventually_ge_atTop 256] with n raw big
  intro k hk kn small c hc
  exact raw_outer_range_of_signs big hc (fun j hj hsmall => raw k j hk kn small hj hsmall)

theorem fixed_raw_outer_range (k : ℕ) (hk : 2≤k) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, 12/5≤c → RawOuterRange n k ⌈Real.sqrt n/c⌉₊ := by
  filter_upwards [fixed_raw_outer_brackets k hk,eventually_ge_atTop 256] with n raw big
  exact fun c hc => raw_outer_range_of_signs big hc raw

end LongCycle.Series

