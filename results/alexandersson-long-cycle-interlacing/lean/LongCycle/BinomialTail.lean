import LongCycle.OccupancyBounds
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace LongCycle.Series
open Polynomial
open scoped BigOperators

def binTail (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1-k), bernsteinPolynomial ℝ n (k+j)

theorem binTail_eval (n k : ℕ) (x : ℝ) :
    (binTail n k).eval x =
      ∑ j ∈ (Finset.range (n+1)).filter (k≤·), binMass n j x := by
  have hi : (Finset.range (n+1)).filter (k≤·) = Finset.Ico k (n+1) := by
    ext i; simp [and_comm]
  rw [hi,Finset.sum_Ico_eq_sum_range,binTail,eval_finset_sum]
  simp [bernsteinPolynomial,binMass]

theorem telescope {A : Type*} [AddCommGroup A] (f : ℕ→A) (k d : ℕ) :
    ∑ i ∈ Finset.range d, (f (k+i)-f (k+i+1)) = f k-f (k+d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ,ih,Nat.add_succ]; abel

theorem binTail_derivative (n k : ℕ) (h : k≤n+1) :
    (binTail (n+1) (k+1)).derivative = C ((n:ℝ)+1)*bernsteinPolynomial ℝ n k := by
  simp only [binTail,map_sum,Nat.add_sub_add_right,show ∀ j, k+1+j=k+j+1 by intro j; omega,
    bernsteinPolynomial.derivative_succ_aux,← Finset.mul_sum]
  rw [telescope, Nat.add_sub_of_le h,bernsteinPolynomial.eq_zero_of_lt _ (Nat.lt_succ_self _),sub_zero]
  simp

theorem binTail_mono {n k : ℕ} (h₀ : 0<k) (h₁ : k≤n) :
    MonotoneOn (fun x => (binTail n k).eval x) (Set.Icc 0 1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
  let p := binTail (m+1) (r+1)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) p.differentiable.continuous.continuousOn p.differentiable.differentiableOn
  intro x hx
  rw [Polynomial.deriv,binTail_derivative m r (by omega),eval_mul,eval_C]
  apply mul_nonneg (by positivity)
  simpa [binMass,bernsteinPolynomial] using binMass_nonneg (interior_subset hx) m r

theorem binTail_zero (n k : ℕ) (hk : 0<k) : (binTail n k).eval 0 = 0 := by
  rw [binTail,eval_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [bernsteinPolynomial.eval_at_0, if_neg (by omega)]

theorem binTail_one (n k : ℕ) (hk : k≤n) : (binTail n k).eval 1 = 1 := by
  rw [binTail,eval_finset_sum]
  simp only [bernsteinPolynomial.eval_at_1]
  rw [Finset.sum_eq_single (n-k),if_pos (Nat.add_sub_of_le hk)]
  · intro i hi h
    rw [if_neg (by omega)]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- The left-endpoint bound for the increasing binomial survival polynomial.
A finite-difference proof avoids numerical integration of beta densities. -/
theorem binTail_grid (n k u : ℕ) (hk : 0<k) (hn : k≤n) (hu : 0<u) :
    (∑ b ∈ Finset.range u, (binTail n k).eval ((b:ℝ)/u)) ≤
      (u:ℝ)*((n+1-k:ℕ):ℝ)/((n:ℝ)+1) := by
  let P : ℝ[X] := ∑ j ∈ Finset.range (n+1-k), binTail (n+1) (k+j+1)
  let B := binTail n k
  have hd : P.derivative = C ((n:ℝ)+1)*B := by
    change (∑ j ∈ Finset.range (n+1-k), binTail (n+1) (k+j+1)).derivative = _
    rw [map_sum,show C ((n:ℝ)+1)*B = ∑ j ∈ Finset.range (n+1-k), C ((n:ℝ)+1)*bernsteinPolynomial ℝ n (k+j) by
      simp [B,binTail,Finset.mul_sum]]
    apply Finset.sum_congr rfl
    intro i hi
    exact binTail_derivative _ _ (by have := Finset.mem_range.mp hi; omega)
  have ha : P.eval 0=0 := by simp [P,eval_finset_sum,binTail_zero]
  have hb : P.eval 1=((n+1-k:ℕ):ℝ) := by
    simp only [P,eval_finset_sum]
    trans ∑ _i ∈ Finset.range (n+1-k), (1:ℝ)
    · apply Finset.sum_congr rfl; intro i hi
      exact binTail_one _ _ (by have := Finset.mem_range.mp hi; omega)
    · simp
  let x (b : ℕ) : ℝ := (b:ℝ)/u
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have inc (b : ℕ) (hb : b<u) :
      ((n:ℝ)+1)*B.eval (x b)/u ≤ P.eval (x (b+1))-P.eval (x b) := by
    have h₀ : 0≤x b := div_nonneg (Nat.cast_nonneg b) up.le
    have h₁ : x (b+1)≤1 := (div_le_one up).mpr (by exact_mod_cast (show b+1≤u by omega))
    have hxy : x b<x (b+1) := (div_lt_div_iff_of_pos_right up).2 (by exact_mod_cast (Nat.lt_succ_self b))
    have hsub (y : ℝ) (hy : y ∈ Set.Icc (x b) (x (b+1))) : y ∈ Set.Icc 0 1 :=
      ⟨h₀.trans hy.1,hy.2.trans h₁⟩
    have hc := (convex_Icc (x b) (x (b+1))).mul_sub_le_image_sub_of_le_deriv
      P.differentiable.continuous.continuousOn P.differentiable.differentiableOn
      (C:=((n:ℝ)+1)*B.eval (x b)) (fun y hy => by
        rw [Polynomial.deriv,hd,eval_mul,eval_C]
        have hmem := interior_subset hy
        exact mul_le_mul_of_nonneg_left (binTail_mono hk hn (hsub _ ⟨le_rfl,hxy.le⟩) (hsub _ hmem) hmem.1) (by positivity))
      (x b) ⟨le_rfl,hxy.le⟩ (x (b+1)) ⟨hxy.le,le_rfl⟩ hxy.le
    have xx : x (b+1)-x b = 1/(u:ℝ) := by dsimp [x]; push_cast; ring
    simpa only [xx,mul_one_div] using hc
  have hh := Finset.sum_le_sum (fun b hb => inc b (Finset.mem_range.mp hb))
  simp only [div_eq_mul_inv] at hh
  rw [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_range_sub (fun i => P.eval (x i)),
    show x u=1 by dsimp [x]; exact div_self up.ne',show x 0=0 by simp [x],ha,hb,sub_zero] at hh
  apply (le_div_iff₀ (by positivity : (0:ℝ)<n+1)).2
  rw [←div_eq_mul_inv] at hh
  have hh' := (div_le_iff₀ up).mp hh
  change (∑ b ∈ Finset.range u, B.eval (x b))*((n:ℝ)+1) ≤ _
  nlinarith only [hh']

end LongCycle.Series
