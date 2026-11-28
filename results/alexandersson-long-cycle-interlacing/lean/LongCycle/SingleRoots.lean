import LongCycle.KernelPair
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
namespace LongCycle
open Polynomial
open scoped BigOperators Topology

/-- x=1/(1-t) carries the negative real axis onto (0,1). -/
def toUnit (t : ℝ) := 1/(1-t)
def fromUnit (x : ℝ) := (x-1)/x

theorem toUnit_mem {t : ℝ} (ht : t < 0) : toUnit t ∈ Set.Ioo 0 1 := by
  have h : 0 < 1-t := by linarith
  exact ⟨one_div_pos.mpr h, (div_lt_one h).mpr (by linarith)⟩

theorem fromUnit_neg {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : fromUnit x < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr hx.2) hx.1

theorem toUnit_lt {t u : ℝ} (h : t < u) (hu : u < 0) : toUnit t < toUnit u :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem fromUnit_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : fromUnit x < fromUnit y := by
  have hy := hx.trans h
  apply (div_lt_div_iff₀ hx hy).2
  nlinarith

theorem from_toUnit {t : ℝ} (ht : t < 0) : fromUnit (toUnit t) = t := by
  have h : 1-t ≠ 0 := by linarith
  unfold fromUnit toUnit
  field_simp
  ring

/-- The polynomial extension to x=0 avoids a Rolle argument at infinity. -/
def compact (p : ℝ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, p.coeff i * (x-1)^i * x^(n-i)

theorem compact_continuous (p : ℝ[X]) (n : ℕ) : Continuous (compact p n) := by
  unfold compact
  fun_prop

theorem compact_zero (p : ℝ[X]) (n : ℕ) : compact p n 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have h : n-i ≠ 0 := by have := Finset.mem_range.mp hi; omega
  simp [h]

theorem compact_eval {p : ℝ[X]} {n : ℕ} (hd : p.natDegree < n) {x : ℝ} (hx : x ≠ 0) :
    compact p n x = x^n * p.eval (fromUnit x) := by
  rw [eval_eq_sum_range' hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ n := (Finset.mem_range.mp hi).le
  have he : x^n = x^i*x^(n-i) := by rw [←pow_add, Nat.add_sub_of_le h]
  rw [he]
  simp only [fromUnit, div_pow]
  field_simp

theorem compact_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hd : p.natDegree < n)
    {x : ℝ} (hx : 0 < x) (hcrit : deriv (compact p n) x = 0) :
    (n:ℝ)*x*p.eval (fromUnit x) + p.derivative.eval (fromUnit x) = 0 := by
  have hnum : HasDerivAt (fun y : ℝ => y-1) 1 x := by simpa using (hasDerivAt_id x).sub_const 1
  have harg : HasDerivAt fromUnit (1/x^2) x := by
    convert hnum.div (hasDerivAt_id x) hx.ne' using 1
    simp
  have hder := ((hasDerivAt_pow n x).mul ((p.hasDerivAt (fromUnit x)).comp x harg))
  have heq : (fun y => y^n*p.eval (fromUnit y)) =ᶠ[nhds x] compact p n :=
    (eventually_ne_nhds hx.ne').mono fun _ hy => (compact_eval hd hy).symm
  have hval := (hder.congr_of_eventuallyEq heq.symm).deriv
  rw [hcrit] at hval
  have h₁ : x^(n-1) = x^(n-2)*x := by rw [←pow_succ]; congr 1; omega
  have h₂ : x^n = x^(n-2)*x^2 := by rw [←pow_add]; congr 1; omega
  have hpos : 0 < x^(n-2) := pow_pos hx _
  change 0 = (n:ℝ)*x^(n-1)*p.eval (fromUnit x) +
    x^n*(p.derivative.eval (fromUnit x)*(1/x^2)) at hval
  rw [h₁,h₂] at hval
  field_simp [hx.ne'] at hval
  apply (mul_eq_zero.mp (show x^(n-2)*((n:ℝ)*x*p.eval (fromUnit x) + p.derivative.eval (fromUnit x)) = 0 by
    nlinarith only [hval])).resolve_left hpos.ne'

theorem real_single_rec (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    (realE (n+1) (n+1)).eval t =
      (n:ℝ)*t*(realE n n).eval t + t*(1-t)*(realE n n).derivative.eval t := by
  simp [realE,single_rec n hn,Polynomial.derivative_map]


theorem padded_mono {d : ℕ} (a : Fin d → ℝ) (ha : StrictMono a)
    (h : ∀ i, a i ∈ Set.Ioo 0 1) :
    StrictMono (Fin.cons 0 (Fin.snoc a 1) : Fin (d+2) → ℝ) := by
  have hs : StrictMono (Fin.snoc a 1 : Fin (d+1) → ℝ) := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact False.elim (lt_irrefl _ hij)
      | cast i => simpa using (h i).2
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
      | cast i => simpa using ha (Fin.castSucc_lt_castSucc_iff.mp hij)
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact False.elim (lt_irrefl _ hij)
    | succ j =>
      simp only [Fin.cons_zero,Fin.cons_succ]
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using (h j).1
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
    | succ j => simpa using hs (Fin.succ_lt_succ_iff.mp hij)

/-- One Rolle step. The two added points are the endpoints of the compact
interval. Its consecutive critical points give all of the next row's roots. -/
theorem single_rolle_step {d : ℕ} (a : Fin d → ℝ) (hd : 1 ≤ d)
    (ha : FullRoots (normalizedE (d+2) (d+2)) a) (hneg : ∀ i, a i < 0) :
    StrictNegativePair (normalizedE (d+2) (d+2)) (normalizedE (d+3) (d+3)) d := by
  let n := d+2
  let p := realE n n
  have shape := shape_all_sizes n n (by dsimp [n]; omega) le_rfl
  have shape' := shape_all_sizes (n+1) (n+1) (by dsimp [n]; omega) le_rfl
  have hp : p.natDegree < n := by
    obtain ⟨_,_,_,deg⟩ := edge_coefficients (n:=d+1) (k:=d+2) (by omega) (by omega)
    change ((E (d+2) (d+2)).map (Int.castRingHom ℝ)).natDegree < d+2
    change (E (d+2) (d+2)).natDegree = d+1 at deg
    exact (natDegree_map_le.trans_lt (by omega))
  have root (i : Fin d) : (normalizedE n n).IsRoot (a i) := by
    apply (mem_roots ha.1).mp
    rw [ha.2.2.2]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let v := fun i => toUnit (a i)
  let sites : Fin (d+2) → ℝ := Fin.cons 0 (Fin.snoc v 1)
  have hvm : StrictMono v := fun i j h => toUnit_lt (ha.2.2.1 h) (hneg j)
  have hm : StrictMono sites := padded_mono v hvm fun i => toUnit_mem (hneg i)
  have hleft : sites 0 = 0 := Fin.cons_zero _ _
  have hright : sites (Fin.last (d+1)) = 1 := by
    change sites (Fin.last d).succ = 1
    simp [sites]
  have hzero (i : Fin (d+2)) : compact p n (sites i) = 0 := by
    induction i using Fin.cases with
    | zero => rw [hleft,compact_zero]
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        change compact p n (sites (Fin.last (d+1))) = 0
        rw [hright,compact_eval hp one_ne_zero]
        simp [p,fromUnit,shape.1]
      | cast i =>
        have hv : sites i.castSucc.succ = toUnit (a i) := by simp [sites,v]
        rw [hv,compact_eval hp (toUnit_mem (hneg i)).1.ne',from_toUnit (hneg i)]
        simp [p,shape.1,show (normalizedE n n).eval (a i) = 0 from root i]
  choose c loc critical using fun i : Fin (d+1) =>
    exists_deriv_eq_zero (hm (Fin.castSucc_lt_succ i)) (compact_continuous p n).continuousOn
      ((hzero i.castSucc).trans (hzero i.succ).symm)
  have hc (i : Fin (d+1)) : c i ∈ Set.Ioo 0 1 := by
    rw [←hleft,←hright]
    exact ⟨(hm.monotone (Fin.zero_le _)).trans_lt (loc i).1,
      (loc i).2.trans_le (hm.monotone (Fin.le_last _))⟩
  have hcm : StrictMono c := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (loc i.castSucc).2.trans (loc i.succ).1
  let b := fun i => fromUnit (c i)
  have hbm : StrictMono b := fun i _ hij => fromUnit_lt (hc i).1 (hcm hij)
  have hbr (i : Fin (d+1)) : (normalizedE (n+1) (n+1)).IsRoot (b i) := by
    have hi := compact_critical (by dsimp [n]; omega : 2 ≤ n) hp (hc i).1 (critical i)
    have hx := (hc i).1.ne'
    have hfactor : 1-b i = 1/(c i) := by dsimp [b,fromUnit]; field_simp; ring
    have hs : (realE (n+1) (n+1)).eval (b i) = 0 := by
      rw [real_single_rec n (by dsimp [n]; omega),hfactor]
      change (n:ℝ)*b i*p.eval (b i) + b i*(1/c i)*p.derivative.eval (b i) = 0
      change (n:ℝ)*c i*p.eval (b i) + p.derivative.eval (b i) = 0 at hi
      field_simp [hx]
      linear_combination (b i) * hi
    rw [shape'.1,eval_mul,eval_X] at hs
    exact (mul_eq_zero.mp hs).resolve_left (fromUnit_neg (hc i)).ne
  refine ⟨a,b,ha,exhaust_roots shape'.2.2.2.ne_zero (by rw [shape'.2.2.1]; dsimp [n]; omega)
    b hbm hbr,fun j => fromUnit_neg (hc j),?_⟩
  intro i
  have hv : sites i.castSucc.succ = toUnit (a i) := by simp [sites,v]
  have hl := fromUnit_lt (hc i.castSucc).1 (loc i.castSucc).2
  have hr := fromUnit_lt (toUnit_mem (hneg i)).1 (show toUnit (a i) < c i.succ by
    rw [←hv]; exact (loc i.succ).1)
  rw [hv,from_toUnit (hneg i)] at hl
  rw [from_toUnit (hneg i)] at hr
  exact ⟨hl,hr⟩

theorem single_pairs (d : ℕ) (hd : 1 ≤ d) :
    StrictNegativePair (normalizedE (d+2) (d+2)) (normalizedE (d+3) (d+3)) d := by
  induction d, hd using Nat.le_induction with
  | base =>
    let a : Fin 1 → ℝ := fun _ => -1
    have hshape := shape_all_sizes 3 3 (by decide) le_rfl
    apply single_rolle_step a (by decide)
    · apply exhaust_roots hshape.2.2.2.ne_zero hshape.2.2.1 a
      · intro i j hij
        omega
      · intro i
        simp only [normalizedE,realE,three_cycle,integerPoly_map,divX_natPoly]
        norm_num [a,IsRoot,natPoly]
    · intro i; norm_num [a]
  | succ d hd ih =>
    obtain ⟨_,b,_,hb,hn,_⟩ := ih
    exact single_rolle_step b (by omega) hb hn

theorem single_cycle_interlacing {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hsmall : n+1 < 2*k) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  have h := single_pairs (n-2) (by omega)
  rw [show n-2+2=n by omega,show n-2+3=n+1 by omega] at h
  simpa only [normalizedE,realE,single_eq_E hkn (by omega : n<2*k),
    single_eq_E (by omega : k≤n+1) hsmall] using h

end LongCycle
