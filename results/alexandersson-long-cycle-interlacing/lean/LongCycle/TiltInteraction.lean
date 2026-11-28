import LongCycle.TiltLattice
import LongCycle.CutoffMass

noncomputable section
namespace LongCycle.Tilt
open scoped BigOperators

private def H (N : ℕ) : ℝ := ∑ q ∈ Finset.range N, 1/((q:ℝ)+1)

private theorem harmonic_bound {N : ℕ} (hn : 0<N) : H N ≤ 1+Real.log (N:ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => simp [H]
  | succ m ih =>
    let x := (m:ℝ)+1
    have xp : 0<x := by dsimp [x]; positivity
    have yp : 0<x+1 := by positivity
    have log := Real.log_le_sub_one_of_pos (div_pos xp yp)
    rw [Real.log_div xp.ne' yp.ne',show x/(x+1)-1 = -1/(x+1) by field_simp; ring] at log
    have e : H (m+1+1)=H (m+1)+1/(x+1) := by simp [H,x,Finset.sum_range_succ]
    rw [e]
    push_cast at ih ⊢
    change H (m+1)≤1+Real.log x at ih
    change H (m+1)+1/(x+1)≤1+Real.log (x+1)
    rw [neg_div] at log
    linarith only [ih,log]

private theorem harmonic_packing (D : Finset ℤ) (i : ℤ) (g : ℤ→ℝ) (N : ℕ) (hn : 0<N)
    (hi : i∉D) (hg : ∀ j ∈ D, 0≤g j ∧ g j≤1) (hm : (∑ j ∈ D, g j)≤2*(N:ℝ)) :
    (∑ j ∈ D, g j/((j-i).natAbs:ℝ)) ≤ 2*H N := by
  classical
  let b (q : ℕ) := 1/((q:ℝ)+1)-1/(N:ℝ)
  let z (j : ℤ) (q : ℕ) := (if j=i+((q:ℤ)+1) then b q else 0)+(if j=i-((q:ℤ)+1) then b q else 0)
  have np : (0:ℝ)<N := by exact_mod_cast hn
  have bp (q : ℕ) (hq : q<N) : 0≤b q := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hq))
  have zp (j : ℤ) (q : ℕ) (hq : q<N) : 0≤z j q := by
    unfold z
    apply add_nonneg <;> split <;> first | exact bp q hq | exact le_refl 0
  have point (j : ℤ) (hj : j∈D) :
      g j/((j-i).natAbs:ℝ) ≤ g j/(N:ℝ) + ∑ q ∈ Finset.range N, z j q := by
    let r := (j-i).natAbs
    have ne : j≠i := by rintro rfl; exact hi hj
    have rp : 0<r := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
    have gp := hg j hj
    by_cases hr : N≤r
    · have h := div_le_div_of_nonneg_left gp.1 np (by exact_mod_cast hr : (N:ℝ)≤r)
      exact h.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun q hq => zp j q (Finset.mem_range.mp hq))))
    let q := r-1
    have hq : q<N := by dsimp [q]; omega
    have qr : q+1=r := by dsimp [q]; omega
    have qcast : (q:ℝ)+1=(r:ℝ) := by exact_mod_cast qr
    have icast : (q:ℤ)+1=(r:ℤ) := by exact_mod_cast qr
    have side : j=i+((q:ℤ)+1) ∨ j=i-((q:ℤ)+1) := by
      rw [icast]
      dsimp [r]
      rw [Int.natCast_natAbs]
      rcases le_or_gt i j with h|h
      · left; rw [abs_of_nonneg (by omega)]; omega
      · right; rw [abs_of_nonpos (by omega)]; omega
    have one : b q ≤ z j q := by
      unfold z
      rcases side with hs|hs
      · rw [if_pos hs]
        apply le_add_of_nonneg_right
        split <;> first | exact bp q hq | exact le_refl 0
      · rw [if_pos hs]
        apply le_add_of_nonneg_left
        split <;> first | exact bp q hq | exact le_refl 0
    have term := Finset.single_le_sum (f:=z j) (fun q hq => zp j q (Finset.mem_range.mp hq))
      (Finset.mem_range.mpr hq)
    have hb := bp q hq
    have mul := mul_le_mul_of_nonneg_right gp.2 hb
    dsimp only [b] at mul one
    rw [qcast] at mul one
    change g j/(r:ℝ)≤_
    simp only [div_eq_mul_inv,one_mul,mul_sub] at mul one ⊢
    linarith only [mul,one,term]
  have costs (q : ℕ) (hq : q<N) : (∑ j ∈ D, z j q)≤2*b q := by
    unfold z
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
    split <;> split <;> linarith only [bp q hq]
  have st := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_comm (s:=D)] at st
  have lim := Finset.sum_le_sum (fun q (hq : q∈Finset.range N) => costs q (Finset.mem_range.mp hq))
  rw [← Finset.mul_sum] at lim
  have hb : ∑ q ∈ Finset.range N, b q = H N - 1 := by
    simp only [b,H,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  rw [hb] at lim
  have cap : (∑ j ∈ D, g j)/(N:ℝ)≤2 := (div_le_iff₀ np).2 hm
  linarith only [st,lim,cap]

/-- Exact pole spacing in the interaction weight. -/
theorem interaction_term {k : ℕ} (hk : 1≤k) (i j : ℤ) (s : ℝ) :
    ‖poleMultiplier s j‖^k/‖1-poleMultiplier s j/poleMultiplier s i‖ =
    (‖pole s 0‖/(2*Real.pi))*(‖poleMultiplier s j‖^(k-1)/((j-i).natAbs:ℝ)) := by
  let R := ‖pole s 0‖
  have rc : (R:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr (pole_ne_zero s 0))
  have pj := pole_ne_zero s j
  have pi := pole_ne_zero s i
  have eq : 1-poleMultiplier s j/poleMultiplier s i=(pole s j-pole s i)/pole s j := by
    change 1-(R/pole s j)/(R/pole s i)=_
    field_simp [pj,pi,rc]
  have diff : pole s j-pole s i = ((2*((i:ℝ)-(j:ℝ))*Real.pi:ℝ):ℂ)*Complex.I := by
    push_cast; unfold pole; ring
  have sep : ‖pole s j-pole s i‖=2*Real.pi*((j-i).natAbs:ℝ) := by
    rw [diff,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),Int.cast_natAbs,Int.cast_abs,Int.cast_sub,abs_sub_comm]
    ring
  have pw : ‖poleMultiplier s j‖^k=‖poleMultiplier s j‖^(k-1)*‖poleMultiplier s j‖ := by
    conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
  rw [eq,norm_div,sep,pw]
  have h : ‖poleMultiplier s j‖ = R/‖pole s j‖ := by simp [poleMultiplier,R]
  rw [h]
  change _ = (R/(2*Real.pi))*((R/‖pole s j‖)^(k-1)/((j-i).natAbs:ℝ))
  field_simp [norm_ne_zero_iff.mpr pj]

/-- Finite pivot interactions obey the harmonic bound uniformly in the
coordinate, degree, cutoff, pivot and truncating set of poles. -/
theorem interaction_large_ratio {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ}
    (hs : 0≤s) (ht : s≤3*Real.sqrt n) (hc : s≤2*(k:ℝ)) (T : Finset ℤ) (i : ℤ) :
    poleInteraction k T (poleMultiplier s) i ≤
      (129/200)*(1+Real.log (2+(4/5)*Real.sqrt ((n:ℝ)/k))) := by
  let L := (n:ℝ)/k
  let A := scale s k
  let N := ⌈1+Real.pi*A/4⌉₊
  let D := T.erase i
  let g (j : ℤ) := ‖poleMultiplier s j‖^(k-1)
  have ap : 0<A := scale_pos (by omega) s
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have cap := Nat.le_ceil (1+Real.pi*A/4)
  have ceil' := Nat.ceil_lt_add_one (show 0≤1+Real.pi*A/4 by positivity)
  change 1+Real.pi*A/4≤(N:ℝ) at cap
  change (N:ℝ)<(1+Real.pi*A/4)+1 at ceil'
  have np : 0<(N:ℝ) := by linarith only [cap,mul_pos Real.pi_pos ap]
  have nn : 0<N := by exact_mod_cast np
  have bm := lattice_zero (by omega : 5≤k) s D
  have hp := harmonic_packing D i g N nn (Finset.notMem_erase i T) (fun j _ =>
    ⟨pow_nonneg (norm_nonneg _) _,pow_le_one₀ (norm_nonneg _) (transition_unit_norm s j)⟩)
    (by change ∑ j ∈ D, ‖poleMultiplier s j‖^(k-1) ≤ _; change _≤2+Real.pi*A/2 at bm; linarith)
  have hlog : (N:ℝ)≤2+4/5*Real.sqrt L := by
    have ab : A≤101/100*Real.sqrt L := scale_large_ratio hk hl hs ht
    have pi3 : Real.pi≤315/100 := by linarith only [Real.pi_lt_d2]
    have pr := mul_le_mul pi3 ab ap.le (by norm_num)
    nlinarith only [pr,ceil',Real.sqrt_nonneg L]
  have ub := (harmonic_bound nn).trans (add_le_add_left (Real.log_le_log np hlog) 1)
  have hnlog : 0≤1+Real.log (2+4/5*Real.sqrt L) := by
    have h := Real.log_nonneg (show 1≤2+4/5*Real.sqrt L by linarith [Real.sqrt_nonneg L])
    linarith
  have rcap := interaction_radius hk hs hc
  have rnon : 0≤‖pole s 0‖/(2*Real.pi) := by positivity
  unfold poleInteraction
  change (∑ j ∈ D, ‖poleMultiplier s j‖^k/‖1-poleMultiplier s j/poleMultiplier s i‖)/(k:ℝ) ≤ _
  rw [Finset.sum_congr rfl (fun j _ => interaction_term (by omega : 1≤k) i j s),
    ←Finset.mul_sum]
  calc
    _ ≤ ((‖pole s 0‖/(2*Real.pi))*(2*(1+Real.log (2+4/5*Real.sqrt L))))/k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left ub (by norm_num))) rnon) kp.le
    _ = (‖pole s 0‖/(Real.pi*k))*(1+Real.log (2+4/5*Real.sqrt L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right rcap hnlog

end LongCycle.Tilt

