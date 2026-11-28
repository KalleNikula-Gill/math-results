import LongCycle.HalfSigns
import LongCycle.Phase

noncomputable section
namespace LongCycle

/-- Sign-test error bounds, allowing independent positive rescaling of the
two consecutive rows. The scales and the errors can depend on the coordinate. -/
def PhaseBoundsAt (n k : ℕ) (s φ : ℝ) : Prop :=
  ∃ a b H θ V W : ℝ, 0 < a ∧ 0 < b ∧ 0 < H ∧ 0 < Real.sin θ ∧
    |a*scaledValue n k s/H - Real.cos φ| ≤ V ∧
    |(b*scaledValue (n+1) k s - Real.cos θ*(a*scaledValue n k s))/(H*Real.sin θ)
        + Real.sin φ| ≤ W ∧ V^2+W^2 < 1

theorem PhaseBoundsAt.peak {n k j : ℕ} {s : ℝ}
    (h : PhaseBoundsAt n k s (j*Real.pi)) : 0 < (-1:ℝ)^j * scaledValue n k s := by
  obtain ⟨a,b,H,θ,V,W,ha,_,hH,_,hv,_,hunit⟩ := h
  have hV : V < 1 := by nlinarith [sq_nonneg (V-1),sq_nonneg W,abs_nonneg (a*scaledValue n k s/H-Real.cos (j*Real.pi))]
  have hh : Real.cos (j*Real.pi) = (-1:ℝ)^j := by simpa using Real.cos_add_nat_mul_pi 0 j
  rw [hh] at hv
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow,one_mul]
    rw [he.neg_one_pow] at hv
    have hx : 0 < a*scaledValue n k s/H := by linarith [(abs_le.mp hv).1]
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hH).mp hx) ha.le
  · rw [ho.neg_one_pow,neg_one_mul,neg_pos]
    rw [ho.neg_one_pow] at hv
    have hx : a*scaledValue n k s/H < 0 := by linarith [(abs_le.mp hv).2]
    exact neg_of_mul_neg_right (by simpa using (div_lt_iff₀ hH).mp hx) ha.le

theorem PhaseBoundsAt.root {n k j : ℕ} {s φ : ℝ}
    (h : PhaseBoundsAt n k s φ) (hl : j*Real.pi < φ) (hu : φ < (j+1:ℝ)*Real.pi)
    (hz : scaledValue n k s = 0) : 0 < (-1:ℝ)^(j+1) * scaledValue (n+1) k s := by
  obtain ⟨a,b,H,θ,V,W,_,hb,hH,hθ,hv,hw,hunit⟩ := h
  have neg := phase_comparison hH hθ hv hw hunit (by rw [hz,mul_zero])
  have pos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (by linarith : φ-j*Real.pi<Real.pi)
  rw [Real.sin_sub_nat_mul_pi] at pos
  rw [pow_succ]
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow,one_mul] at pos
    rw [he.neg_one_pow,one_mul,neg_one_mul,neg_pos]
    exact neg_of_mul_neg_right (neg_of_mul_neg_left neg pos.le) hb.le
  · rw [ho.neg_one_pow,neg_one_mul,neg_pos] at pos
    rw [ho.neg_one_pow,neg_one_mul,neg_neg,one_mul]
    exact pos_of_mul_pos_right (pos_of_mul_neg_left neg pos.le) hb.le

/-- Combining the outer brackets with a moving phase. If the cutoff is
short of the first marked phase Jπ, the proof starts at the exact phase
crossing. Only a sign at the cutoff itself can be required. -/
theorem interlacing_from_phase_and_brackets {n k J : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {s₀ : ℝ} (hs : 0 ≤ s₀)
    (l u : ℕ → ℝ)
    (width : ∀ j, 1 ≤ j → j < J → s₀ ≤ l j ∧ l j < u j)
    (ordered : ∀ j, 1 ≤ j → j+1 < J → u (j+1) ≤ l j)
    (cross : ∀ j, 1 ≤ j → j < J → scaledValue n k (l j)*scaledValue n k (u j) < 0)
    (upper : ∀ j, 1 ≤ j → j < J → ∀ x ∈ Set.Ioo (l j) (u j), scaledValue n k x = 0 →
      0 < (-1:ℝ)^(j+1) * scaledValue (n+1) k x)
    (φ : ℝ → ℝ) (hc : ContinuousOn φ (Set.Icc 0 s₀)) (hm : StrictAntiOn φ (Set.Icc 0 s₀))
    (start : φ 0 = (n:ℝ)*Real.pi/2) (finish : φ s₀ < ((J:ℝ)+1)*Real.pi)
    (endpoint : (J:ℝ)*Real.pi < φ s₀ → 0 < (-1:ℝ)^J * scaledValue n k s₀)
    (bounds : ∀ x ∈ Set.Icc 0 s₀, PhaseBoundsAt n k x (φ x)) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  let peak (j : ℕ) := (j:ℝ)*Real.pi
  let target (j : ℕ) := max (φ s₀) (peak j)
  have h₀ : (0:ℝ) ∈ Set.Icc 0 s₀ := ⟨le_rfl,hs⟩
  have h₁ : s₀ ∈ Set.Icc 0 s₀ := ⟨hs,le_rfl⟩
  have inc (j : ℕ) : peak j < peak (j+1) := by dsimp [peak]; push_cast; linarith [Real.pi_pos]
  have before (j : ℕ) (hj : J < j) : φ s₀ < peak j := by
    have hh : (J:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hj
    exact finish.trans_le (mul_le_mul_of_nonneg_right hh Real.pi_pos.le)
  have exact_target (j : ℕ) (hj : J < j) : target j = peak j := max_eq_right (before j hj).le
  have pick (j : ℕ) (hj : j ≤ n/2) : ∃ x ∈ Set.Icc 0 s₀, φ x = target j := by
    apply intermediate_value_Icc' hs hc
    refine ⟨le_max_left _ _,max_le (hm.antitoneOn h₀ h₁ hs) ?_⟩
    rw [start]
    have h2 : 2*(j:ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    dsimp [peak]
    linarith only [mul_le_mul_of_nonneg_right h2 Real.pi_pos.le]
  let mark := fun j => if hj : j ≤ n/2 then (pick j hj).choose else 0
  have spec (j : ℕ) (hj : j ≤ n/2) : mark j ∈ Set.Icc 0 s₀ ∧ φ (mark j) = target j := by
    simpa only [mark,dif_pos hj] using (pick j hj).choose_spec
  have step (j : ℕ) (hj : J ≤ j) (hi : j < n/2) : mark (j+1) < mark j := by
    have ha := spec j hi.le
    have hb := spec (j+1) hi
    apply (hm.lt_iff_gt ha.1 hb.1).mp
    rw [ha.2,hb.2,exact_target (j+1) (by omega)]
    exact max_lt (before _ (by omega)) (inc j)
  have mark_sign (j : ℕ) (hj : J ≤ j) (hi : j ≤ n/2) :
      0 < (-1:ℝ)^j * scaledValue n k (mark j) := by
    have hs' := spec j hi
    by_cases hit : φ s₀ ≤ peak j
    · apply PhaseBoundsAt.peak
      simpa only [hs'.2,target,max_eq_right hit,peak] using bounds _ hs'.1
    · have jeq : j = J := by
        by_contra h; exact hit (before j (by omega)).le
      subst j
      have eqn : φ (mark J) = φ s₀ := hs'.2.trans (max_eq_left (lt_of_not_ge hit).le)
      rw [hm.injOn hs'.1 h₁ eqn]
      exact endpoint (lt_of_not_ge hit)
  let L (j : ℕ) := if j+1 < J then l (j+1) else mark (j+2)
  let U (j : ℕ) := if j+1 < J then u (j+1) else mark (j+1)
  apply interlacing_of_positive_brackets hk hkn L U
  · intro j hj
    dsimp only [L,U]
    split_ifs with hjOuter
    · exact ⟨hs.trans (width _ (by omega) hjOuter).1,(width _ (by omega) hjOuter).2⟩
    · exact ⟨(spec _ (by omega)).1.1,step _ (by omega) hj⟩
  · intro j hj
    dsimp only [L,U]
    by_cases a : j+1+1 < J
    · simp only [if_pos a,if_pos (show j+1<J by omega)]
      exact ordered _ (by omega) a
    · simp only [if_neg a]
      by_cases b : j+1 < J
      · simp only [if_pos b]
        exact (spec _ (by omega)).1.2.trans (width _ (by omega) b).1
      · simp only [if_neg b]
        exact le_rfl
  · intro j hj
    dsimp only [L,U]
    split_ifs with hj'
    · exact cross _ (by omega) hj'
    · have ho := mul_pos (mark_sign (j+2) (by omega) (by omega)) (mark_sign (j+1) (by omega) (by omega))
      rw [mul_mul_mul_comm,←pow_add,show j+2+(j+1)=1+2*(j+1) by omega,
        pow_add,pow_mul] at ho
      norm_num at ho
      exact ho
  · intro j hj x hx hz
    dsimp only [L,U] at hx
    split_ifs at hx with hj'
    · exact upper _ (by omega) hj' x hx hz
    · have a := spec (j+2) (by omega)
      have b := spec (j+1) (by omega)
      have mem : x ∈ Set.Icc 0 s₀ := ⟨a.1.1.trans hx.1.le,hx.2.le.trans b.1.2⟩
      apply (bounds _ mem).root (j := j+1) _ _ hz
      · have lo := hm mem b.1 hx.2
        rw [b.2] at lo
        exact (le_max_right _ _).trans_lt lo
      · have hi := hm a.1 mem hx.1
        rw [a.2,exact_target _ (by omega)] at hi
        simp only [peak,Nat.cast_add,Nat.cast_ofNat] at hi
        push_cast
        linarith only [hi]
  · intro ho
    have hn := ho.neg_one_pow (α := ℝ)
    have symm_center := scaled_reflection n k (by omega) 0
    rw [neg_zero,hn,neg_one_mul] at symm_center
    have hodd : 2*(n/2)+1=n := by obtain ⟨i,hi⟩ := ho; omega
    have hn' : 2*((n/2:ℕ):ℝ)+1=n := by exact_mod_cast hodd
    apply (bounds 0 h₀).root (j := n/2)
    · rw [start]
      nlinarith only [mul_pos Real.pi_pos (show (0:ℝ)<1 by norm_num),congrArg (fun a : ℝ => a*Real.pi) hn']
    · rw [start]
      nlinarith only [Real.pi_pos,congrArg (fun a : ℝ => a*Real.pi) hn']
    · linarith

end LongCycle
