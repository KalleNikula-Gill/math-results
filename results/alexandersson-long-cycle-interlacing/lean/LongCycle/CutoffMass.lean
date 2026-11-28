import LongCycle.CycleFactorShifts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

noncomputable section
namespace LongCycle

open Complex PowerSeries Filter
open scoped BigOperators PowerSeries Topology

/-- The sum of the norms of the first N+1 formal coefficients. -/
def prefixNorm (N : ℕ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ j ∈ Finset.range (N+1), ‖PowerSeries.coeff j f‖

private theorem prefixNorm_nonneg (N : ℕ) (f : ℂ⟦X⟧) : 0≤prefixNorm N f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem prefixNorm_mul_le (N : ℕ) (f g : ℂ⟦X⟧) :
    prefixNorm N (f*g) ≤ prefixNorm N f * prefixNorm N g := by
  classical
  let a := fun i => ‖PowerSeries.coeff i f‖
  let b := fun i => ‖PowerSeries.coeff i g‖
  let F := fun i j => if i≤j then a i*b (j-i) else 0
  have row (j : ℕ) (hj : j ≤ N) : ‖PowerSeries.coeff j (f*g)‖ ≤
      ∑ i ∈ Finset.range (N+1), F i j := by
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul]
    calc
      _ = ∑ i ∈ Finset.range (j+1), F i j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [F,a,b,Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (by intros; apply ite_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) le_rfl)
  have col (i : ℕ) (hi : i ≤ N) :
      ∑ j ∈ Finset.range (N+1), F i j ≤ a i * prefixNorm N g := by
    have split : N+1=i+(N-i+1) := by omega
    nth_rw 1 [split]
    rw [Finset.sum_range_add]
    have zero : ∑ j ∈ Finset.range i, F i j=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [F,not_le.mpr (Finset.mem_range.mp hj)]
    rw [zero,zero_add]
    simp only [F,Nat.le_add_right,if_true,Nat.add_sub_cancel_left,←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (by intros; exact norm_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), ∑ i ∈ Finset.range (N+1), F i j :=
      Finset.sum_le_sum fun j hj => row j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1), F i j := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range (N+1), a i * prefixNorm N g :=
      Finset.sum_le_sum fun i hi => col i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = _ := by rw [←Finset.sum_mul]; rfl

private theorem prefixNorm_prod_le {ι : Type*} (T : Finset ι) (N : ℕ) (f : ι → ℂ⟦X⟧) :
    prefixNorm N (∏ i ∈ T, f i) ≤ ∏ i ∈ T, prefixNorm N (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [prefixNorm,PowerSeries.coeff_one,apply_ite (fun x : ℂ => ‖x‖)]
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha]
    exact (prefixNorm_mul_le _ _ _).trans (mul_le_mul_of_nonneg_left ih (prefixNorm_nonneg _ _))

private theorem prefixNorm_shift_le {k : ℕ} (hk : 3≤k) (N : ℕ) (w : ℂ) (hw : ‖w‖≤1) :
    prefixNorm N (cycleShiftSeries k w) ≤ (2/(k:ℝ))*‖w‖^k := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  let a := fun j => if k≤j then |cycleDelta k j| else 0
  have total : (∑ j ∈ Finset.range (N+1), a j) ≤ 2/(k:ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k+(N+1)), a j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (by intros; exact ite_nonneg (abs_nonneg _) le_rfl)
      _ = variation k k (N+1) := by
        rw [Finset.sum_range_add]
        have zero : ∑ j ∈ Finset.range k, a j = 0 := Finset.sum_eq_zero fun j hj => by
          simp [a,not_le.mpr (Finset.mem_range.mp hj)]
        simp [zero,a,variation]
      _ ≤ _ := (le_div_iff₀ kp).2 ((mul_comm _ _).trans_le (variation_full_finite hk _))
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), a j*‖w‖^k := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [cycleShiftSeries,PowerSeries.coeff_mk,a]
      by_cases good : k≤j
      · simp only [if_pos good,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hw good) (abs_nonneg _)
      · simp [good]
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right total (by positivity)

/-- A uniform bound on the absolute mass of *each* product of selected
shift numerators. It holds before imposing either coefficient cutoff. -/
theorem prefixNorm_selected_shifts {k : ℕ} (hk : 3≤k) {ι : Type*} (T : Finset ι)
    (w : ι → ℂ) (hw : ∀ i∈T, ‖w i‖≤1) (N : ℕ) :
    prefixNorm N (∏ i ∈ T, cycleShiftSeries k (w i)) ≤
      (2/(k:ℝ))^T.card * ∏ i ∈ T, ‖w i‖^k := by
  calc
    _ ≤ ∏ i ∈ T, prefixNorm N (cycleShiftSeries k (w i)) := prefixNorm_prod_le _ _ _
    _ ≤ ∏ i ∈ T, (2/(k:ℝ))*‖w i‖^k := Finset.prod_le_prod
      (fun i _ => prefixNorm_nonneg _ _) (fun i hi => prefixNorm_shift_le hk N (w i) (hw i hi))
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]

/-- The contribution of one selected set in the power-set expansion. -/
def selectedPart {ι : Type*} (k : ℕ) (T : Finset ι) (w : ι → ℂ) : ℂ⟦X⟧ :=
  (∏ i ∈ T, cycleShiftSeries k (w i)) * ∏ i ∈ T, geometricFactor (w i)

private theorem coeff_as_shifted_sum (f g : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f*g) = ∑ D ∈ Finset.range (n+1), PowerSeries.coeff D f *
      PowerSeries.coeff n (PowerSeries.X^D*g) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro D hD
  rw [PowerSeries.coeff_X_pow_mul',if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hD))]

private theorem coeff_as_shifted_sum_succ (f g : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f*g) = ∑ D ∈ Finset.range (n+2), PowerSeries.coeff D f *
      PowerSeries.coeff n (PowerSeries.X^D*g) := by
  rw [Finset.sum_range_succ,PowerSeries.coeff_X_pow_mul',if_neg (by omega),mul_zero,add_zero]
  exact coeff_as_shifted_sum _ _ _

/-- A selected shift numerator can be kept as a single convolution
instead of enumerating every individual shift. -/
theorem selectedPart_difference {ι : Type*} [DecidableEq ι] (k : ℕ) (T : Finset ι)
    (w : ι → ℂ) (card : 2≤T.card) (inj : Set.InjOn w T) (nz : ∀ i∈T, w i ≠ 0)
    (n : ℕ) (c : ℂ) :
    PowerSeries.coeff (n+1) (selectedPart k T w) -
      c*PowerSeries.coeff n (selectedPart k T w) =
      ∑ D ∈ Finset.range (n+2),
        PowerSeries.coeff D (∏ i ∈ T, cycleShiftSeries k (w i)) *
        ∑ i ∈ T, (w i-c)*w i^((n:ℤ)-(D:ℤ)) *
          ∏ j ∈ T.erase i, (1-w j/w i)⁻¹ := by
  unfold selectedPart
  rw [coeff_as_shifted_sum _ _ (n+1),coeff_as_shifted_sum_succ _ _ n,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro D hD
  have h := shiftedGeometric_difference T w card inj nz n D c
  rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hD))] at h
  unfold shiftedGeometricProduct at h
  linear_combination PowerSeries.coeff D (∏ i ∈ T, cycleShiftSeries k (w i)) * h

private theorem small_weight_power {w : ℂ} (hn : w≠0) (hw : ‖w‖≤1) {n D : ℕ}
    (hD : D≤n+1) : ‖w^((n:ℤ)-(D:ℤ))‖ ≤ ‖w‖⁻¹ := by
  have e : (n:ℤ)-(D:ℤ) = ((n+1-D:ℕ):ℤ)-1 := by omega
  rw [norm_zpow,e,zpow_sub₀ (norm_ne_zero_iff.mpr hn),zpow_natCast,zpow_one,div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hw)

/-- Absolute error bound for the entire consecutive difference of one
selected set. It holds for every order, including orders at a cutoff. -/
theorem selectedPart_difference_le {k : ℕ} (hk : 3≤k) {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (w : ι → ℂ) (card : 2≤T.card) (inj : Set.InjOn w T)
    (nz : ∀ i∈T, w i ≠ 0) (hw : ∀ i∈T, ‖w i‖≤1) (n : ℕ) (c : ℂ) :
    ‖PowerSeries.coeff (n+1) (selectedPart k T w) -
      c*PowerSeries.coeff n (selectedPart k T w)‖ ≤
      ((2/(k:ℝ))^T.card * ∏ j ∈ T, ‖w j‖^k) *
        ∑ i ∈ T, ‖w i-c‖*‖w i‖⁻¹ * ∏ j ∈ T.erase i, ‖1-w j/w i‖⁻¹ := by
  let B := ∏ i ∈ T, cycleShiftSeries k (w i)
  let M := ∑ i ∈ T, ‖w i-c‖*‖w i‖⁻¹ * ∏ j ∈ T.erase i, ‖1-w j/w i‖⁻¹
  have pos : 0≤M := Finset.sum_nonneg fun _ _ => by positivity
  have inner (D : ℕ) (hD : D≤n+1) :
      ‖∑ i ∈ T, (w i-c)*w i^((n:ℤ)-(D:ℤ)) * ∏ j ∈ T.erase i, (1-w j/w i)⁻¹‖ ≤ M := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    simp only [norm_mul,norm_prod,norm_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (small_weight_power (nz i hi) (hw i hi) hD) (norm_nonneg _))
        (by positivity)
  rw [selectedPart_difference k T w card inj nz]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ D ∈ Finset.range (n+2), ‖PowerSeries.coeff D B‖*M := by
      apply Finset.sum_le_sum
      intro D hD
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inner D (Nat.lt_succ_iff.mp (Finset.mem_range.mp hD))) (norm_nonneg _)
    _ = prefixNorm (n+1) B*M := by rw [←Finset.sum_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (prefixNorm_selected_shifts hk T w hw (n+1)) pos

/-- The sum of all selections with at least two factors in a finite pole
product. -/
def multiPart {ι : Type*} (k : ℕ) (S : Finset ι) (w : ι → ℂ) : ℂ⟦X⟧ :=
  ∑ T ∈ S.powerset.filter (fun T => 2≤T.card), selectedPart k T w

private def pairCost (k : ℕ) {ι : Type*} (w : ι → ℂ) (i j : ι) : ℝ :=
  ((2/(k:ℝ))*‖w j‖^k)*‖1-w j/w i‖⁻¹

private def pivotCost (k : ℕ) {ι : Type*} (w : ι → ℂ) (c : ℂ) (i : ι) : ℝ :=
  (2/(k:ℝ))*‖w i‖^(k-1)*‖w i-c‖

private theorem selectedPart_pivot_bound {k : ℕ} (hk : 3≤k) {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (w : ι → ℂ) (card : 2≤T.card) (inj : Set.InjOn w T)
    (nz : ∀ i∈T, w i ≠ 0) (hw : ∀ i∈T, ‖w i‖≤1) (n : ℕ) (c : ℂ) :
    ‖PowerSeries.coeff (n+1) (selectedPart k T w) -
      c*PowerSeries.coeff n (selectedPart k T w)‖ ≤
      ∑ i ∈ T, pivotCost k w c i * ∏ j ∈ T.erase i, pairCost k w i j := by
  apply (selectedPart_difference_le hk T w card inj nz hw n c).trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have product : (2/(k:ℝ))^T.card * ∏ j ∈ T, ‖w j‖^k =
      ∏ j ∈ T, ((2/(k:ℝ))*‖w j‖^k) := by rw [Finset.prod_mul_distrib,Finset.prod_const]
  have pow : ‖w i‖^k=‖w i‖^(k-1)*‖w i‖ := by
    conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
  rw [product,←Finset.mul_prod_erase T _ hi]
  simp only [pairCost,pivotCost,Finset.prod_mul_distrib,Finset.prod_const,pow]
  have norm : ‖w i‖ ≠ 0 := norm_ne_zero_iff.mpr (nz i hi)
  field_simp [norm]

private theorem sum_pointed_subsets {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p : ι → ℝ) (v : ι → ι → ℝ) :
    (∑ T ∈ S.powerset.filter (fun T => 2≤T.card),
      ∑ i ∈ T, p i * ∏ j ∈ T.erase i, v i j) =
      ∑ i ∈ S, p i * ((∏ j ∈ S.erase i, (1+v i j))-1) := by
  classical
  let F (T : Finset ι) (i : ι) :=
    if i∈T ∧ 2≤T.card then p i*∏ j ∈ T.erase i, v i j else 0
  have row (T : Finset ι) (hT : T∈S.powerset) :
      (if 2≤T.card then ∑ i ∈ T, p i*∏ j ∈ T.erase i, v i j else 0) =
      ∑ i ∈ S, F T i := by
    by_cases h : 2≤T.card
    · rw [if_pos h]
      simp only [F,h,and_true,←Finset.sum_filter]
      apply Finset.sum_congr _ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun hi => ⟨Finset.mem_powerset.mp hT hi,hi⟩,And.right⟩
    · simp [h,F]
  rw [Finset.sum_filter]
  calc
    _ = ∑ T ∈ S.powerset, ∑ i ∈ S, F T i := Finset.sum_congr rfl row
    _ = ∑ i ∈ S, ∑ T ∈ S.powerset, F T i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have ne : i∉S.erase i := Finset.notMem_erase _ _
      have exp : ∑ T ∈ S.powerset, F T i =
          (∑ T ∈ (S.erase i).powerset, F T i) + ∑ T ∈ (S.erase i).powerset, F (insert i T) i := by
        have e := Finset.sum_powerset_insert ne (fun T => F T i)
        rwa [Finset.insert_erase hi] at e
      rw [exp]
      have zero : ∑ T ∈ (S.erase i).powerset, F T i = 0 := by
        apply Finset.sum_eq_zero
        intro T hT
        exact if_neg (fun hc => ne (Finset.mem_powerset.mp hT hc.1))
      rw [zero,zero_add,Finset.prod_one_add]
      let G (T : Finset ι) := ∏ j ∈ T, v i j
      have empty : (∅ : Finset ι)∈(S.erase i).powerset := Finset.empty_mem_powerset _
      have split : (∑ T ∈ (S.erase i).powerset, G T) - 1 =
          ∑ T ∈ (S.erase i).powerset.erase ∅, G T := by
        rw [←Finset.sum_erase_add _ _ empty]; simp [G]
      change _ = p i * ((∑ T ∈ (S.erase i).powerset, G T)-1)
      rw [split,Finset.mul_sum,←Finset.sum_erase_add _ _ empty]
      have fempty : F (insert i ∅) i=0 := by simp [F]
      rw [fempty,add_zero]
      apply Finset.sum_congr rfl
      intro T hT
      have mt := Finset.mem_erase.mp hT
      have ni : i∉T := fun hi => ne (Finset.mem_powerset.mp mt.2 hi)
      have card : 2≤(insert i T).card := by
        rw [Finset.card_insert_of_notMem ni]
        have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr mt.1)
        omega
      simp [F,G,card,Finset.erase_insert ni]

/-- Total interaction with the other selected poles on the finite lattice. -/
def poleInteraction {ι : Type*} [DecidableEq ι] (k : ℕ) (S : Finset ι) (w : ι → ℂ) (i : ι) : ℝ :=
  (∑ j ∈ S.erase i, ‖w j‖^k/‖1-w j/w i‖)/(k:ℝ)

/-- Absolute bound after summing all multi-pole selections, with a
constant independent of the requested degree and both moving cutoffs. -/
theorem multiPart_difference_bound {k : ℕ} (hk : 3≤k) {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι → ℂ) (inj : Set.InjOn w S)
    (nz : ∀ i∈S, w i ≠ 0) (hw : ∀ i∈S, ‖w i‖≤1) (n : ℕ) (c : ℂ) :
    ‖PowerSeries.coeff (n+1) (multiPart k S w) -
      c*PowerSeries.coeff n (multiPart k S w)‖ ≤
      (2/(k:ℝ))*∑ i ∈ S, ‖w i‖^(k-1)*‖w i-c‖*
        (Real.exp (2*poleInteraction k S w i)-1) := by
  classical
  rw [multiPart,map_sum,map_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ T ∈ S.powerset.filter (fun T => 2≤T.card),
          ∑ i ∈ T, pivotCost k w c i * ∏ j ∈ T.erase i, pairCost k w i j := by
      apply Finset.sum_le_sum
      intro T hT
      have h := Finset.mem_filter.mp hT
      have sub := Finset.mem_powerset.mp h.1
      exact selectedPart_pivot_bound hk T w h.2 (inj.mono sub)
        (fun i hi => nz i (sub hi)) (fun i hi => hw i (sub hi)) n c
    _ = ∑ i ∈ S, pivotCost k w c i * ((∏ j ∈ S.erase i, (1+pairCost k w i j))-1) :=
      sum_pointed_subsets _ _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have cost (j : ι) : 0≤pairCost k w i j := by unfold pairCost; positivity
      have prod : (∏ j ∈ S.erase i, (1+pairCost k w i j)) ≤
          ∏ j ∈ S.erase i, Real.exp (pairCost k w i j) :=
        Finset.prod_le_prod (fun j _ => by linarith [cost j]) (fun j _ => by
          simpa [add_comm] using Real.add_one_le_exp (pairCost k w i j))
      rw [←Real.exp_sum] at prod
      have eq : ∑ j ∈ S.erase i, pairCost k w i j = 2*poleInteraction k S w i := by
        simp only [poleInteraction,Finset.sum_div,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold pairCost
        ring
      rw [eq] at prod
      have pos : 0≤pivotCost k w c i := by unfold pivotCost; positivity
      apply (mul_le_mul_of_nonneg_left (sub_le_sub_right prod 1) pos).trans_eq
      unfold pivotCost
      ring

private theorem lowSubsets_sum {ι A : Type*} [DecidableEq ι] [AddCommMonoid A]
    (S : Finset ι) (f : Finset ι → A) :
    (∑ T ∈ S.powerset.filter (fun T => ¬2≤T.card), f T) =
      f ∅ + ∑ i ∈ S, f {i} := by
  classical
  have eq : S.powerset.filter (fun T => ¬2≤T.card) =
      insert ∅ (S.image fun i => ({i}:Finset ι)) := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro ⟨sub,card⟩
      by_cases empty : T=∅
      · exact Or.inl empty
      · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : T.card=1)
        exact Or.inr ⟨i,sub (Finset.mem_singleton_self i),rfl⟩
    · rintro (rfl|⟨i,hi,rfl⟩)
      · simp
      · simp [hi]
  rw [eq,Finset.sum_insert (by simp)]
  congr 1
  exact Finset.sum_image (fun i _ j _ e => Finset.singleton_injective e)

private theorem actual_product_coeff {k : ℕ} (hk : 3≤k) (s : ℝ) (S : Finset ℤ)
    {m : ℕ} (hm : 0<m) :
    PowerSeries.coeff m (poleProduct k s S) =
      (cycleProbability k m:ℂ) * ∑ i ∈ S, ((‖pole s 0‖:ℂ)/pole s i)^m +
      PowerSeries.coeff m (multiPart k S (fun i => (‖pole s 0‖:ℂ)/pole s i)) := by
  let w := fun i : ℤ => (‖pole s 0‖:ℂ)/pole s i
  have parts := Finset.sum_filter_add_sum_filter_not S.powerset
    (fun T : Finset ℤ => 2≤T.card) (fun T => selectedPart k T w)
  rw [lowSubsets_sum] at parts
  have base : selectedPart k ∅ w = 1 := by simp [selectedPart]
  have single (i : ℤ) : selectedPart k {i} w = cycleFactor k (w i)-1 := by
    simp [selectedPart,cycleFactor_shifts hk]
  have split : poleProduct k s S = multiPart k S w + (1+∑ i ∈ S, (cycleFactor k (w i)-1)) := by
    simp only [base,single] at parts
    rw [poleProduct_subsets hk]
    exact parts.symm
  rw [split,map_add,map_add,map_sum,PowerSeries.coeff_one,if_neg hm.ne',zero_add]
  simp only [map_sub,PowerSeries.coeff_one,if_neg hm.ne',sub_zero,cycleFactor,PowerSeries.coeff_mk]
  rw [←Finset.mul_sum,add_comm]

/-- The exact singleton remainder, evaluated on the permutation model. -/
def singletonRemainder (k n : ℕ) (s : ℝ) : ℂ :=
  (angularValue n k s:ℂ) - (cycleProbability k n:ℂ)*polePowerSum s n

theorem polePowerSum_hasSum (s : ℝ) {m : ℕ} (hm : 2≤m) :
    HasSum (fun i : ℤ => ((‖pole s 0‖:ℂ)/pole s i)^m) (polePowerSum s m) := by
  have sm : Summable (fun i : ℤ => ‖(1:ℂ)/(pole s i)^m‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (pole_term_bound s m)
      (poleMajorant_summable m (by omega))
  have weights := sm.of_norm.mul_left ((‖pole s 0‖:ℂ)^m)
  apply Summable.hasSum
  simpa only [div_pow,div_eq_mul_inv,mul_pow,inv_pow,one_mul] using weights

theorem multiPart_coeff_tendsto {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s)
    {m : ℕ} (hm : 2≤m) :
    Tendsto (fun S : Finset ℤ => PowerSeries.coeff m
      (multiPart k S (fun i => (‖pole s 0‖:ℂ)/pole s i)))
      atTop (𝓝 (singletonRemainder k m s)) := by
  have sum : Tendsto (fun S : Finset ℤ => ∑ i ∈ S, ((‖pole s 0‖:ℂ)/pole s i)^m)
      atTop (𝓝 (polePowerSum s m)) := polePowerSum_hasSum s hm
  have tend := (poleProduct_coeff_tendsto hk hs m).sub
    (sum.const_mul (cycleProbability k m:ℂ))
  apply tend.congr
  intro S
  have e := actual_product_coeff hk s S (m:=m) (by omega)
  change PowerSeries.coeff m (poleProduct k s S) - _ = _
  rw [e]
  ring

private theorem normalizedWeights_inj (s : ℝ) : Function.Injective (fun i => (‖pole s 0‖:ℂ)/pole s i) := by
  intro i j e
  have rn : (‖pole s 0‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (pole_ne_zero s 0))
  have eq := (div_eq_div_iff (pole_ne_zero s i) (pole_ne_zero s j)).mp e
  exact pole_injective s (mul_left_cancel₀ rn eq).symm

/-- A degree-independent estimate on all finite pole sets passes to the
genuine permutation numerator at a given adjacent pair. The hypotheses
involve only the pole geometry and the chosen multiplier. -/
theorem singletonRemainder_difference_le {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s)
    {n : ℕ} (hn : 2≤n) (c : ℂ) (A : ℝ)
    (bound : ∀ S : Finset ℤ,
      let w := fun i => (‖pole s 0‖:ℂ)/pole s i
      (2/(k:ℝ))*∑ i ∈ S, ‖w i‖^(k-1)*‖w i-c‖*
        (Real.exp (2*poleInteraction k S w i)-1) ≤ A) :
    ‖singletonRemainder k (n+1) s - c*singletonRemainder k n s‖ ≤ A := by
  let w := fun i => (‖pole s 0‖:ℂ)/pole s i
  have rn : (‖pole s 0‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (pole_ne_zero s 0))
  have nw (i : ℤ) : ‖w i‖≤1 := by
    simp only [w,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact (div_le_one (norm_pos_iff.mpr (pole_ne_zero s i))).2 (nearest_pole s i)
  have tend := ((multiPart_coeff_tendsto hk hs (show 2≤n+1 by omega)).sub
    ((multiPart_coeff_tendsto hk hs hn).const_mul c)).norm
  apply le_of_tendsto tend
  exact Filter.Eventually.of_forall fun S =>
    (multiPart_difference_bound hk S w (normalizedWeights_inj s).injOn
      (fun i _ => div_ne_zero rn (pole_ne_zero s i)) (fun i _ => nw i) n c).trans (bound S)

end LongCycle
