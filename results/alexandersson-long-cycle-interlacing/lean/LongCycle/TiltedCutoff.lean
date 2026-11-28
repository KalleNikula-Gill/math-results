import LongCycle.CutoffMass

noncomputable section
namespace LongCycle

open Complex PowerSeries
open scoped BigOperators PowerSeries

/-- True exactly for pivots whose reciprocal pole radius is below the
positive exponential tilt. -/
def retainPole (t : ℝ) (w : ℂ) : Prop := 1 < ‖w‖*t

private theorem cutoff_compensation {q t : ℝ} (qp : 0<q) (qu : q≤1) (t1 : 1≤t)
    {n m D : ℕ} (nm : m=n ∨ m=n+1)
    (outside : (D≤m ∧ q*t≤1) ∨ (m<D ∧ 1≤q*t)) :
    q^((n:ℤ)-(D:ℤ)) ≤ q⁻¹*(t^D/t^n) := by
  have tp : 0<t := zero_lt_one.trans_le t1
  have z : (q*t)^((m:ℤ)-(D:ℤ)) ≤ 1 := by
    rcases outside with ⟨hD,hq⟩|⟨hD,hq⟩
    · rw [←Nat.cast_sub hD,zpow_natCast]
      exact pow_le_one₀ (mul_nonneg qp.le tp.le) hq
    · rw [show (m:ℤ)-(D:ℤ) = -(((D-m:ℕ):ℤ)) by omega,zpow_neg,zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hq)
  rw [mul_zpow] at z
  have y : q^((m:ℤ)-(D:ℤ)) ≤ t^((D:ℤ)-(m:ℤ)) := by
    rw [show (D:ℤ)-(m:ℤ) = -((m:ℤ)-(D:ℤ)) by omega,zpow_neg,←one_div,
      le_div_iff₀ (zpow_pos tp _)]
    exact z
  have lo : q^((n:ℤ)-(D:ℤ)) ≤ q⁻¹*q^((m:ℤ)-(D:ℤ)) := by
    rcases nm with rfl|rfl
    · exact le_mul_of_one_le_left (zpow_nonneg qp.le _) ((one_le_inv₀ qp).2 qu)
    · rw [show ((n+1:ℕ):ℤ)-(D:ℤ) = ((n:ℤ)-(D:ℤ))+1 by omega,zpow_add_one₀ qp.ne']
      field_simp; rfl
  apply lo.trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr qp.le)
  rw [←zpow_natCast,←zpow_natCast (a:=t) (n:=n),←zpow_sub₀ tp.ne']
  exact y.trans (zpow_le_zpow_right₀ t1 (by omega))

/-- The coefficient norm of a selected numerator after weighting total
shift `D` by `t^D`. The assumption only concerns the genuine cycle variation
and can be verified independently of every pole, degree, and truncation. -/
theorem tilted_selected_mass {k : ℕ} (t V : ℝ) (ht : 0≤t)
    (variationBound : ∀ N, (∑ v ∈ Finset.range (N+1),
      if k≤v then |cycleDelta k v| *t^v else 0) ≤ V)
    {ι : Type*} (U : Finset ι) (w : ι → ℂ) (hw : ∀ i∈U, ‖w i‖≤1) (N : ℕ) :
    (∑ D ∈ Finset.range (N+1), ‖PowerSeries.coeff D (∏ i ∈ U, cycleShiftSeries k (w i))‖*t^D) ≤
      V^U.card * ∏ i ∈ U, ‖w i‖^k := by
  let F := fun i => PowerSeries.rescale (t:ℂ) (cycleShiftSeries k (w i))
  have eq : prefixNorm N (∏ i ∈ U, F i) = ∑ D ∈ Finset.range (N+1),
      ‖PowerSeries.coeff D (∏ i ∈ U, cycleShiftSeries k (w i))‖*t^D := by
    change prefixNorm N (∏ i ∈ U, PowerSeries.rescale (t:ℂ) (cycleShiftSeries k (w i))) = _
    rw [←map_prod]
    simp only [prefixNorm,PowerSeries.coeff_rescale,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ht]
    exact Finset.sum_congr rfl fun D _ => mul_comm _ _
  have single (i : ι) (hi : i∈U) : prefixNorm N (F i) ≤ V*‖w i‖^k := by
    calc
      _ ≤ ∑ v ∈ Finset.range (N+1), (if k≤v then |cycleDelta k v| *t^v else 0)*‖w i‖^k := by
        apply Finset.sum_le_sum
        intro v hv
        simp only [F,PowerSeries.coeff_rescale,cycleShiftSeries,PowerSeries.coeff_mk]
        by_cases good : k≤v
        · simp only [if_pos good,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
          have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) (hw i hi) good)
            (mul_nonneg (abs_nonneg (cycleDelta k v)) (pow_nonneg ht v))
          convert h using 1; ring
        · simp [good]
      _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (variationBound N) (by positivity)
  have prod {W : Finset ι} : prefixNorm N (∏ i ∈ W, F i) ≤ ∏ i ∈ W, prefixNorm N (F i) := by
    classical
    induction W using Finset.induction_on with
    | empty => simp [prefixNorm,PowerSeries.coeff_one,apply_ite (fun x:ℂ => ‖x‖)]
    | @insert i W hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi]
      exact (prefixNorm_mul_le _ _ _).trans (mul_le_mul_of_nonneg_left ih
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  rw [←eq]
  apply prod.trans
  calc
    _ ≤ ∏ i ∈ U, V*‖w i‖^k := Finset.prod_le_prod
      (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) single
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]

/-- One pivot's divided-difference kernel at a prescribed shift. -/
def pivotTerm {ι : Type*} [DecidableEq ι] (U : Finset ι) (w : ι → ℂ) (i : ι)
    (n D : ℕ) (c : ℂ) :=
  (w i-c)*w i^((n:ℤ)-(D:ℤ)) * ∏ j ∈ U.erase i, (1-w j/w i)⁻¹

/-- Truncated full-pivot amplitude at a chosen set of poles. The upper
shift cap is independent of the coefficient order. -/
def retainedPart {ι : Type*} [DecidableEq ι] (k : ℕ) (U : Finset ι) (w : ι → ℂ)
    (t : ℝ) (cap n : ℕ) (c : ℂ) : ℂ := by
  classical
  exact ∑ D ∈ Finset.range (cap+1),
    PowerSeries.coeff D (∏ i ∈ U, cycleShiftSeries k (w i)) *
    ∑ i ∈ U, if retainPole t (w i) then pivotTerm U w i n D c else 0

private theorem masked_pivot_bound {ι : Type*} [DecidableEq ι] (U : Finset ι) (w : ι → ℂ)
    (nz : ∀ i∈U, w i≠0) (hw : ∀ i∈U, ‖w i‖≤1) {t : ℝ} (ht : 1≤t)
    {m n : ℕ} (nm : m=n ∨ m=n+1) (D : ℕ) (c : ℂ) (i : ι) (hi : i∈U) :
    ‖(if D≤m then pivotTerm U w i n D c else 0) -
      (if 1<‖w i‖*t then pivotTerm U w i n D c else 0)‖ ≤
      (t^D/t^n)*(‖w i-c‖*‖w i‖⁻¹ * ∏ j ∈ U.erase i, ‖1-w j/w i‖⁻¹) := by
  have nonneg : 0≤(t^D/t^n)*(‖w i-c‖*‖w i‖⁻¹ * ∏ j ∈ U.erase i, ‖1-w j/w i‖⁻¹) := by
    have := (zero_lt_one.trans_le ht); positivity
  have trade (a : (D≤m ∧ ‖w i‖*t≤1) ∨ (m<D ∧ 1≤‖w i‖*t)) :
      ‖pivotTerm U w i n D c‖ ≤
        (t^D/t^n)*(‖w i-c‖*‖w i‖⁻¹ * ∏ j ∈ U.erase i, ‖1-w j/w i‖⁻¹) := by
    simp only [pivotTerm,norm_mul,norm_zpow,norm_prod,norm_inv]
    have h := cutoff_compensation (norm_pos_iff.mpr (nz i hi)) (hw i hi) ht nm a
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg _))
      (by positivity : 0≤∏ j ∈ U.erase i, ‖1-w j/w i‖⁻¹)).trans_eq
    ring
  split_ifs with h b b
  · simpa only [sub_self,norm_zero] using nonneg
  · simpa only [sub_zero] using trade (Or.inl ⟨h,le_of_not_gt b⟩)
  · simpa only [zero_sub,norm_neg] using trade (Or.inr ⟨lt_of_not_ge h,b.le⟩)
  · simpa only [sub_self,norm_zero] using nonneg

/-- The exponential-tilt comparison for a fixed nonempty selection (also
valid for the empty selection). It handles either D≤n or D≤n+1. On the
omitted and retained parts the same weighted numerator mass bounds the
oppositely directed cutoff errors. -/
theorem tilted_selected_bound {k : ℕ} (t V : ℝ) (ht : 1≤t)
    (variationBound : ∀ N, (∑ v ∈ Finset.range (N+1),
      if k≤v then |cycleDelta k v| * t^v else 0) ≤ V)
    {ι : Type*} [DecidableEq ι] (U : Finset ι) (w : ι → ℂ)
    (nz : ∀ i∈U, w i≠0) (hw : ∀ i∈U, ‖w i‖≤1) {m n cap : ℕ}
    (nm : m=n ∨ m=n+1) (hcap : m≤cap) (c : ℂ) :
    ‖(∑ D ∈ Finset.range (m+1), PowerSeries.coeff D (∏ i ∈ U, cycleShiftSeries k (w i)) *
          ∑ i ∈ U, pivotTerm U w i n D c) -
      retainedPart k U w t cap n c‖ ≤
      (V^U.card*(∏ i ∈ U, ‖w i‖^k)/t^n) *
        ∑ i ∈ U, ‖w i-c‖*‖w i‖⁻¹ * ∏ j ∈ U.erase i, ‖1-w j/w i‖⁻¹ := by
  classical
  let N := ∏ i ∈ U, cycleShiftSeries k (w i)
  let P (D : ℕ) (i : ι) := pivotTerm U w i n D c
  let A (D : ℕ) (i : ι) := if D≤m then P D i else 0
  let B (D : ℕ) (i : ι) := if 1<‖w i‖*t then P D i else 0
  let G (i : ι) := ‖w i-c‖*‖w i‖⁻¹ * ∏ j ∈ U.erase i, ‖1-w j/w i‖⁻¹
  let M := ∑ i ∈ U, G i
  have tp := zero_lt_one.trans_le ht
  have nn : 0≤M := Finset.sum_nonneg fun _ _ => by dsimp [G]; positivity
  have old : (∑ D ∈ Finset.range (m+1), PowerSeries.coeff D N*∑ i ∈ U, P D i) =
      ∑ D ∈ Finset.range (cap+1), PowerSeries.coeff D N*∑ i ∈ U, A D i := by
    calc
      _ = ∑ D ∈ Finset.range (m+1), PowerSeries.coeff D N*∑ i ∈ U, A D i := by
        apply Finset.sum_congr rfl
        intro D hD
        simp [A,Nat.lt_succ_iff.mp (Finset.mem_range.mp hD)]
      _ = _ := Finset.sum_subset (Finset.range_mono (by omega)) (by
        intro D _ hD
        have h : ¬D≤m := fun le => hD (Finset.mem_range.mpr (by omega))
        simp [A,h])
  change ‖(∑ D ∈ Finset.range (m+1), PowerSeries.coeff D N*∑ i ∈ U, P D i) -
      ∑ D ∈ Finset.range (cap+1), PowerSeries.coeff D N*∑ i ∈ U, B D i‖ ≤ _
  rw [old,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have each (D : ℕ) :
      ‖PowerSeries.coeff D N * ∑ i ∈ U, A D i-PowerSeries.coeff D N * ∑ i ∈ U, B D i‖ ≤
      (‖PowerSeries.coeff D N‖*t^D)*(M/t^n) := by
    rw [←mul_sub,←Finset.sum_sub_distrib,norm_mul]
    have h := (norm_sum_le U (fun i => A D i-B D i)).trans
      (Finset.sum_le_sum (fun i hi => masked_pivot_bound U w nz hw ht nm D c i hi))
    rw [←Finset.mul_sum] at h
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq
    dsimp only [M,G]; ring
  apply (Finset.sum_le_sum (fun D _ => each D)).trans
  rw [←Finset.sum_mul]
  have mass := tilted_selected_mass t V tp.le variationBound U w hw cap
  apply (mul_le_mul_of_nonneg_right mass (div_nonneg nn (pow_nonneg tp.le _))).trans_eq
  dsimp only [M,G]; ring

theorem tilted_multi_selection {k : ℕ} (t V : ℝ) (ht : 1≤t)
    (variationBound : ∀ N, (∑ v ∈ Finset.range (N+1),
      if k≤v then |cycleDelta k v| * t^v else 0) ≤ V)
    {ι : Type*} [DecidableEq ι] (U : Finset ι) (w : ι → ℂ) (card : 2≤U.card)
    (inj : Set.InjOn w U) (nz : ∀ i∈U, w i≠0) (hw : ∀ i∈U, ‖w i‖≤1)
    {n cap : ℕ} (hcap : n+1≤cap) (c : ℂ) :
    ‖(PowerSeries.coeff (n+1) (selectedPart k U w)-c*PowerSeries.coeff n (selectedPart k U w)) -
      retainedPart k U w t cap n c‖ ≤
      (V^U.card*(∏ i ∈ U, ‖w i‖^k)/t^n) *
        ∑ i ∈ U, ‖w i-c‖*‖w i‖⁻¹ * ∏ j ∈ U.erase i, ‖1-w j/w i‖⁻¹ := by
  rw [selectedPart_difference k U w card inj nz]
  exact tilted_selected_bound t V ht variationBound U w nz hw (Or.inr rfl) hcap c

private def pivotTruncation {ι : Type*} [DecidableEq ι]
    (k : ℕ) (U : Finset ι) (w : ι → ℂ) (n : ℕ) (c : ℂ) : ℂ :=
  ∑ D ∈ Finset.range (n+2), PowerSeries.coeff D (∏ i ∈ U, cycleShiftSeries k (w i)) *
      ∑ i ∈ U, pivotTerm U w i n D c

private theorem one_truncation {ι : Type*} [DecidableEq ι] (k : ℕ) (hk : 3≤k)
    (w : ι → ℂ) (i : ι) (nz : w i≠0) (n : ℕ) (c : ℂ) :
    pivotTruncation k {i} w n c =
      (w i-c)*(cycleProbability k (n+1):ℂ)*w i^n := by
  let B := cycleShiftSeries k (w i)
  have hS : selectedPart k {i} w = cycleFactor k (w i)-1 := by
    simp [selectedPart,cycleFactor_shifts hk]
  have row := congrArg (PowerSeries.coeff (n+1)) hS
  simp only [selectedPart,Finset.prod_singleton,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,geometricFactor,PowerSeries.coeff_mk,
    map_sub,cycleFactor,PowerSeries.coeff_one,Nat.succ_ne_zero,if_false,sub_zero] at row
  have e (D : ℕ) (hD : D≤n+1) :
      w i^((n:ℤ)-(D:ℤ)) = (w i)⁻¹*w i^(n+1-D) := by
    rw [show (n:ℤ)-(D:ℤ) = -1+((n+1-D:ℕ):ℤ) by omega,zpow_add₀ nz,zpow_neg_one,zpow_natCast]
  simp only [pivotTruncation,Finset.prod_singleton,Finset.sum_singleton,pivotTerm,
    Finset.erase_singleton,Finset.prod_empty,mul_one]
  calc
    _ = ((w i-c)*(w i)⁻¹)*∑ D ∈ Finset.range (n+2),
        PowerSeries.coeff D B * w i^(n+1-D) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      rw [e D (Nat.lt_succ_iff.mp (Finset.mem_range.mp hD))]
      ring
    _ = _ := by
      rw [show (∑ D ∈ Finset.range (n+2), PowerSeries.coeff D B * w i^(n+1-D)) =
        (cycleProbability k (n+1):ℂ)*w i^(n+1) from row,pow_succ]
      field_simp [nz]

private theorem selected_truncation {ι : Type*} [DecidableEq ι] (k : ℕ) (hk : 3≤k)
    (U : Finset ι) (w : ι → ℂ) (inj : Set.InjOn w U) (nz : ∀ i∈U,w i≠0)
    (n : ℕ) (hn : 0<n) (c : ℂ) :
    PowerSeries.coeff (n+1) (selectedPart k U w) - c*PowerSeries.coeff n (selectedPart k U w) =
      pivotTruncation k U w n c +
        (if U.card=1 then c*(cycleDelta k (n+1):ℂ)*∑ i ∈ U, w i^n else 0) := by
  by_cases multi : 2≤U.card
  · rw [if_neg (by omega),add_zero]
    exact selectedPart_difference k U w multi inj nz n c
  by_cases emp : U=∅
  · subst U
    simp [pivotTruncation,selectedPart,hn.ne']
  have one : U.card=1 := by
    have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
    omega
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
  have hS : selectedPart k {i} w = cycleFactor k (w i)-1 := by simp [selectedPart,cycleFactor_shifts hk]
  rw [hS,one_truncation k hk w i (nz i (Finset.mem_singleton_self _))]
  simp only [map_sub,cycleFactor,PowerSeries.coeff_mk,PowerSeries.coeff_one,hn.ne',
    Nat.succ_ne_zero,if_false,sub_zero,Finset.card_singleton,if_true,Finset.sum_singleton,
    cycleDelta,Nat.add_sub_cancel,Complex.ofReal_sub,pow_succ]
  ring

/-- The finite scalar multiplying a retained pole. All degree dependence
sits outside this scalar. -/
def cappedAmplitude {ι : Type*} [DecidableEq ι] (k : ℕ) (S : Finset ι)
    (w : ι → ℂ) (cap : ℕ) (i : ι) : ℂ :=
  ∑ U ∈ S.powerset, if i∈U then
    (∏ j ∈ U.erase i, (1-w j/w i)⁻¹) *
    ∑ D ∈ Finset.range (cap+1), PowerSeries.coeff D (∏ j ∈ U, cycleShiftSeries k (w j)) *
      (w i)⁻¹^D else 0

theorem retainedPart_assemble {ι : Type*} [DecidableEq ι] (k : ℕ) (S : Finset ι)
    (w : ι → ℂ) (nz : ∀ i∈S,w i≠0) (t : ℝ) (cap n : ℕ) (c : ℂ) :
    (∑ U ∈ S.powerset, retainedPart k U w t cap n c) =
      ∑ i ∈ S, if 1<‖w i‖*t then (w i-c)*w i^n * cappedAmplitude k S w cap i else 0 := by
  classical
  let F (U : Finset ι) (i : ι) := (∏ j ∈ U.erase i, (1-w j/w i)⁻¹) *
    ∑ D ∈ Finset.range (cap+1), PowerSeries.coeff D (∏ j ∈ U, cycleShiftSeries k (w j)) * (w i)⁻¹^D
  let G (U : Finset ι) (i : ι) := if 1<‖w i‖*t then (w i-c)*w i^n*(if i∈U then F U i else 0) else 0
  have part (U : Finset ι) (hU : U∈S.powerset) :
      retainedPart k U w t cap n c = ∑ i ∈ S, G U i := by
    have sub := Finset.mem_powerset.mp hU
    have restrict : (∑ i ∈ U,G U i) = ∑ i ∈ S,G U i := Finset.sum_subset sub fun i _ h => by simp [G,h]
    rw [←restrict,retainedPart]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases good : 1<‖w i‖*t
    · simp only [retainPole,good,if_true,G,hi,F,Finset.mul_sum,pivotTerm]
      apply Finset.sum_congr rfl
      intro D _
      rw [zpow_sub₀ (nz i (sub hi)),zpow_natCast,zpow_natCast,inv_pow]
      ring
    · simp [retainPole,good,G]
  rw [Finset.sum_congr rfl part,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : 1<‖w i‖*t
  · simp only [G,h,if_true,←Finset.mul_sum,cappedAmplitude,F]
  · simp [G,h]

private theorem all_pointed {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p : ι → ℝ) (v : ι → ι → ℝ) :
    (∑ U ∈ S.powerset, ∑ i ∈ U, p i*∏ j ∈ U.erase i,v i j) =
      ∑ i ∈ S,p i*∏ j ∈ S.erase i,(1+v i j) := by
  classical
  let F (U : Finset ι) (i : ι) := if i∈U then p i*∏ j ∈ U.erase i,v i j else 0
  have row (U : Finset ι) (hU : U∈S.powerset) :
      (∑ i ∈ U, p i*∏ j ∈ U.erase i,v i j) = ∑ i ∈ S,F U i := by
    calc
      _ = ∑ i ∈ U,F U i := Finset.sum_congr rfl fun i hi => (if_pos hi).symm
      _ = _ := Finset.sum_subset (Finset.mem_powerset.mp hU) fun i _ hi => if_neg hi
  rw [Finset.sum_congr rfl row,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have ni := Finset.notMem_erase i S
  have eq := Finset.sum_powerset_insert ni (fun U => F U i)
  rw [Finset.insert_erase hi] at eq
  rw [eq,Finset.prod_one_add,Finset.mul_sum]
  have zero : ∑ U ∈ (S.erase i).powerset,F U i=0 := Finset.sum_eq_zero fun U hU =>
    if_neg (fun hi => ni (Finset.mem_powerset.mp hU hi))
  rw [zero,zero_add]
  apply Finset.sum_congr rfl
  intro U hU
  have no : i∉U := fun hi => ni (Finset.mem_powerset.mp hU hi)
  simp [F,Finset.erase_insert no]

private theorem all_truncation {ι : Type*} [DecidableEq ι] (k : ℕ) (hk : 3≤k)
    (S : Finset ι) (w : ι → ℂ) (inj : Set.InjOn w S) (nz : ∀ i∈S,w i≠0)
    (n : ℕ) (hn : 0<n) (c : ℂ) :
    PowerSeries.coeff (n+1) (∏ j ∈ S, cycleFactor k (w j)) -
      c*PowerSeries.coeff n (∏ j ∈ S, cycleFactor k (w j)) -
      c*(cycleDelta k (n+1):ℂ)*∑ i ∈ S,w i^n =
      ∑ U ∈ S.powerset,pivotTruncation k U w n c := by
  classical
  have parts : (∏ i ∈ S,cycleFactor k (w i)) = ∑ U ∈ S.powerset,selectedPart k U w := by
    simp only [cycleFactor_shifts hk,Finset.prod_one_add,Finset.prod_mul_distrib,selectedPart]
  have corr : (∑ U ∈ S.powerset, if U.card=1 then c*(cycleDelta k (n+1):ℂ)*∑ i ∈ U,w i^n else 0) =
      c*(cycleDelta k (n+1):ℂ)*∑ i ∈ S,w i^n := by
    rw [←Finset.sum_filter,←Finset.powersetCard_eq_filter,Finset.powersetCard_one,Finset.sum_map,
      Finset.mul_sum]
    simp
  rw [parts,map_sum,map_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  have eq := Finset.sum_congr rfl (s₁:=S.powerset) fun U hU =>
    selected_truncation k hk U w (inj.mono (Finset.mem_powerset.mp hU))
      (fun i hi => nz i (Finset.mem_powerset.mp hU hi)) n hn c
  rw [eq,Finset.sum_add_distrib,corr,add_sub_cancel_right]

/-- The full finite tilted approximation. Its retained scalars are shared
across all degrees, and the only extra consecutive-order term is the
explicit singleton probability increment. -/
theorem tilted_finite_product {k : ℕ} (hk : 3≤k) (t V : ℝ) (ht : 1≤t)
    (variationBound : ∀ N, (∑ v ∈ Finset.range (N+1),
      if k≤v then |cycleDelta k v| * t^v else 0) ≤ V)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℂ)
    (inj : Set.InjOn w S) (nz : ∀ i∈S, w i≠0) (hw : ∀ i∈S, ‖w i‖≤1)
    {n cap : ℕ} (hn : 0<n) (hcap : n+1≤cap) (c : ℂ) :
    ‖PowerSeries.coeff (n+1) (∏ j ∈ S, cycleFactor k (w j)) -
      c*PowerSeries.coeff n (∏ j ∈ S, cycleFactor k (w j)) -
      c*(cycleDelta k (n+1):ℂ)*(∑ i ∈ S,w i^n) -
      ∑ i ∈ S, if 1<‖w i‖*t then (w i-c)*w i^n*cappedAmplitude k S w cap i else 0‖ ≤
      (V/t^n)*∑ i ∈ S, ‖w i‖^(k-1)*‖w i-c‖*
        Real.exp (V*(∑ j ∈ S.erase i, ‖w j‖^k/‖1-w j/w i‖)) := by
  classical
  let cost := fun i j => (V*‖w j‖^k)*‖1-w j/w i‖⁻¹
  let p := fun i => (V/t^n)*‖w i‖^(k-1)*‖w i-c‖
  have vp : 0≤V := by simpa [show ¬k≤0 by omega] using variationBound 0
  have tp := zero_lt_one.trans_le ht
  have vcost (i j : ι) : 0≤cost i j := by dsimp [cost]; positivity
  have point (U : Finset ι) (hu : U∈S.powerset) :
      ‖pivotTruncation k U w n c-retainedPart k U w t cap n c‖ ≤
        ∑ i ∈ U,p i*∏ j ∈ U.erase i,cost i j := by
    have sub := Finset.mem_powerset.mp hu
    apply (tilted_selected_bound t V ht variationBound U w (fun i hi => nz i (sub hi))
      (fun i hi => hw i (sub hi)) (Or.inr rfl) hcap c).trans_eq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have product : V^U.card * ∏ j ∈ U, ‖w j‖^k = ∏ j ∈ U, V*‖w j‖^k := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
    have pow : ‖w i‖^k=‖w i‖^(k-1)*‖w i‖ := by
      conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
    rw [product,←Finset.mul_prod_erase U _ hi]
    simp only [p,cost,Finset.prod_mul_distrib,Finset.prod_const,pow]
    field_simp [norm_ne_zero_iff.mpr (nz i (sub hi))]
  rw [all_truncation k hk S w inj nz n hn c,←retainedPart_assemble k S w nz,
    ←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum point).trans
  rw [all_pointed,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have prod : (∏ j ∈ S.erase i, (1+cost i j)) ≤ ∏ j ∈ S.erase i,Real.exp (cost i j) :=
    Finset.prod_le_prod (fun j _ => by linarith [vcost i j])
      (fun j _ => by simpa [add_comm] using Real.add_one_le_exp (cost i j))
  rw [←Real.exp_sum] at prod
  have eq : ∑ j ∈ S.erase i,cost i j = V*∑ j ∈ S.erase i,‖w j‖^k/‖1-w j/w i‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold cost; ring
  rw [eq] at prod
  apply (mul_le_mul_of_nonneg_left prod (by dsimp [p]; positivity)).trans_eq
  dsimp only [p]; ring

end LongCycle
