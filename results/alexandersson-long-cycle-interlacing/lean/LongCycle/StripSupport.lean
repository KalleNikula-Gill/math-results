import LongCycle.CertificateSound

namespace LongCycle.Finite.ExtendedStrip

def denominatorWide : Nat := 2^320

/-- For a scaled coefficient list in descending degree order. -/
def approxWide (p : List Int) (a : Nat) : Int :=
  p.foldl (fun w c => c - (((a : Int)*w) >>> 320)) 0

def exactWide (p : List Int) (a : Nat) : Int :=
  (p.foldl (fun (wd : Int × Int) c =>
    (c*wd.2 - (a : Int)*wd.1, wd.2*(denominatorWide : Int))) (0,1)).1

/-- Only the strict sign is used. Ambiguous estimates use a cleared denominatorWide. -/
def checkedSignWide (p : List Int) (len a : Nat) : Int :=
  let v := approxWide p a
  if (len : Int) < v then 1 else if v < -(len : Int) then -1 else (exactWide p a).sign


def clippedWide (br : Brackets) (i : Nat) : Bracket :=
  let z := slot br i
  (max 1 z.1, min (denominatorWide-1) z.2)


def fullBoxWide (n : Nat) (br : Brackets) (i : Nat) : Box :=
  if i < half n then
    let z := clippedWide br (half n-1-i)
    ((denominatorWide,z.1),(denominatorWide,z.2))
  else if n-2-half n ≤ i then
    let z := clippedWide br (i-(n-2-half n))
    ((z.2,denominatorWide),(z.1,denominatorWide))
  else ((denominatorWide,denominatorWide-1),(denominatorWide-1,denominatorWide))


def rowGeometryWide (n : Nat) (r : Record) : Bool :=
  let q := r.p.toList.tail
  let sc := q.reverse.map (·*scale)
  every (half n) (fun i =>
    let z := clippedWide r.br i
    (z.1 < z.2) && (checkedSignWide sc q.length z.1 * checkedSignWide sc q.length z.2 < 0)) &&
  every (n-3) (fun i => precedes (fullBoxWide n r.br i) (fullBoxWide n r.br (i+1)))

def pairGeometryWide (n : Nat) (rows : Array Record) : Bool :=
  let a := (slot rows n).br
  let b := (slot rows (n+1)).br
  every (n-2) fun i =>
    precedes (fullBoxWide (n+1) b i) (fullBoxWide n a i) &&
    precedes (fullBoxWide n a i) (fullBoxWide (n+1) b (i+1))


noncomputable section
open Polynomial
set_option exponentiation.threshold 512

/-- Exact Horner evaluation in the coordinate -a/D, with descending coefficients. -/
def evalFromWide (p : List ℤ) (a : ℕ) (w : ℝ) : ℝ :=
  p.foldl (fun (v : ℝ) (c : ℤ) => (c : ℝ) - (a : ℝ)/(denominatorWide : ℝ)*v) w

private theorem denom_posWide : 0 < (denominatorWide:ℝ) := by norm_num [denominatorWide]

private theorem floor_boundsWide (x : ℤ) :
    ((x >>> 320 : ℤ) : ℝ) ≤ (x : ℝ) / denominatorWide ∧
    (x : ℝ) / denominatorWide ≤ ((x >>> 320 : ℤ) : ℝ) + 1 := by
  have hd : 0 < (denominatorWide:ℤ) := by norm_num [denominatorWide]
  rw [Int.shiftRight_eq_div_pow]
  change (((x / (denominatorWide:ℤ)):ℤ):ℝ) ≤ (x:ℝ)/denominatorWide ∧
    (x:ℝ)/denominatorWide ≤ (((x / (denominatorWide:ℤ)):ℤ):ℝ) + 1
  constructor
  · apply (le_div_iff₀ denom_posWide).mpr
    exact_mod_cast Int.ediv_mul_le x hd.ne'
  · apply (div_le_iff₀ denom_posWide).mpr
    exact_mod_cast (Int.lt_ediv_add_one_mul_self x hd).le

theorem approx_error_auxWide (p : List ℤ) (a : ℕ) (ha : a ≤ denominatorWide) (w : ℤ) (z : ℝ) :
    |((p.foldl (fun r c => c - (((a : ℤ)*r) >>> 320)) w : ℤ) : ℝ) - evalFromWide p a z| ≤
      |(w : ℝ)-z| + p.length := by
  let t : ℝ := (a:ℝ)/denominatorWide
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg a) denom_posWide.le
  have hu : t ≤ 1 := (div_le_one denom_posWide).mpr (by exact_mod_cast ha)
  induction p generalizing w z with
  | nil => simp [evalFromWide]
  | cons c p ih =>
    have hb := floor_boundsWide ((a:ℤ)*w)
    have hm : (((a:ℤ)*w:ℤ):ℝ)/denominatorWide = t*(w:ℝ) := by push_cast; dsimp [t]; ring
    rw [hm] at hb
    let f : ℤ := ((a:ℤ)*w) >>> 320
    have herr : |t*(w:ℝ)-(f:ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by dsimp [f]; linarith [hb.1],by dsimp [f]; linarith [hb.2]⟩
    have hstep : |((c-f:ℤ):ℝ)-((c:ℝ)-t*z)| ≤ |(w:ℝ)-z|+1 := by
      calc
        _ = |(t*(w:ℝ)-(f:ℝ)) + t*(z-(w:ℝ))| := by push_cast; congr 1; ring
        _ ≤ |t*(w:ℝ)-(f:ℝ)| + |t*(z-(w:ℝ))| := abs_add_le _ _
        _ ≤ 1 + 1*|z-(w:ℝ)| := by
          rw [abs_mul,abs_of_nonneg ht]
          exact add_le_add herr (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
        _ = _ := by rw [one_mul,abs_sub_comm]; ring
    have hh := ih (c-f) ((c:ℝ)-t*z)
    change _ ≤ _ + ((p.length+1:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact hh.trans (by linarith [hstep])

theorem approx_errorWide (p : List ℤ) (a : ℕ) (ha : a ≤ denominatorWide) :
    |(approxWide p a : ℝ) - evalFromWide p a 0| ≤ p.length := by
  simpa [approxWide] using approx_error_auxWide p a ha 0 0

private theorem exact_invariantWide (p : List ℤ) (a : ℕ) (w d : ℤ) (z : ℝ)
    (hd : (d:ℝ)*z = (denominatorWide:ℝ)*(w:ℝ)) :
    (denominatorWide:ℝ) * ((p.foldl (fun (wd : ℤ × ℤ) c =>
      (c*wd.2-(a:ℤ)*wd.1,wd.2*(denominatorWide:ℤ))) (w,d)).1 : ℝ) =
    ((d:ℝ)*(denominatorWide:ℝ)^p.length) * evalFromWide p a z := by
  induction p generalizing w d z with
  | nil => simpa [evalFromWide] using hd.symm
  | cons c p ih =>
    let D : ℝ := denominatorWide
    let t : ℝ := (a:ℝ)/D
    have ht : D*t = (a:ℝ) := by dsimp [t,D]; field_simp [denom_posWide.ne']
    have hn : ((d*(denominatorWide:ℤ):ℤ):ℝ)*((c:ℝ)-t*z) = D*((c*d-(a:ℤ)*w:ℤ):ℝ) := by
      push_cast
      change (d:ℝ)*D*((c:ℝ)-t*z) = _
      calc
        _ = D*(c:ℝ)*(d:ℝ) - (D*t)*((d:ℝ)*z) := by ring
        _ = _ := by rw [ht,hd]; dsimp [D]; ring
    have hh := ih (c*d-(a:ℤ)*w) (d*(denominatorWide:ℤ)) ((c:ℝ)-t*z) hn
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    change _ = _ * evalFromWide p a ((c:ℝ)-t*z)
    rw [hh]
    push_cast
    ring

theorem exact_identityWide (p : List ℤ) (a : ℕ) :
    (denominatorWide:ℝ)*(exactWide p a : ℝ) = (denominatorWide:ℝ)^p.length * evalFromWide p a 0 := by
  simpa [exactWide] using exact_invariantWide p a 0 1 0 (by simp)

theorem checkedSign_specWide (p : List ℤ) (a : ℕ) (ha : a ≤ denominatorWide) :
    (checkedSignWide p p.length a < 0 ↔ evalFromWide p a 0 < 0) ∧
    (0 < checkedSignWide p p.length a ↔ 0 < evalFromWide p a 0) := by
  have bound := abs_le.mp (approx_errorWide p a ha)
  simp only [checkedSignWide]
  split_ifs with h h'
  · have hc : (p.length:ℝ) < (approxWide p a:ℝ) := by exact_mod_cast h
    have hp : 0 < evalFromWide p a 0 := by linarith [bound.2]
    simp [hp,hp.not_gt]
  · have hc : (approxWide p a:ℝ) < -(p.length:ℝ) := by exact_mod_cast h'
    have hn : evalFromWide p a 0 < 0 := by linarith [bound.1]
    simp [hn,hn.not_gt]
  · have hD := denom_posWide
    have hpow := pow_pos hD p.length
    have hh := exact_identityWide p a
    rcases lt_trichotomy (exactWide p a) 0 with hn | he | hp
    · have hc : (exactWide p a:ℝ) < 0 := by exact_mod_cast hn
      have hv : evalFromWide p a 0 < 0 := by
        by_contra! hg
        have hh' := (mul_neg_of_pos_of_neg hD hc)
        rw [hh] at hh'
        exact hh'.not_ge (mul_nonneg hpow.le hg)
      simp [Int.sign_eq_neg_one_of_neg hn,hv,hv.not_gt]
    · rw [he] at hh ⊢
      have hv : evalFromWide p a 0 = 0 := by simpa [hpow.ne'] using hh.symm
      simp [hv]
    · have hc : 0 < (exactWide p a:ℝ) := by exact_mod_cast hp
      have hv : 0 < evalFromWide p a 0 := by
        by_contra! hg
        have hh' := mul_pos hD hc
        rw [hh] at hh'
        exact hh'.not_ge (mul_nonpos_of_nonneg_of_nonpos hpow.le hg)
      simp [Int.sign_eq_one_of_pos hp,hv,hv.not_gt]


theorem eval_scaledWide (p : List ℤ) (a : ℕ) :
    evalFromWide (p.reverse.map (· * scale)) a 0 =
      (scale : ℝ) * (ofCoeffs p).eval (-(a:ℝ)/denominatorWide) := by
  induction p with
  | nil => simp [evalFromWide,ofCoeffs]
  | cons c p ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    unfold evalFromWide at ih ⊢
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    simp only [ofCoeffs,eval_add,eval_C,eval_mul,eval_X,Int.cast_mul]
    ring

/-- The two endpoint checks used by the large certificate entail a genuine
zero in the open interval, including when a boundary equals zero or one. -/
theorem checked_gap_rootWide (p : List ℤ) (l u : ℕ) (hlu : l < u) (hu : u ≤ denominatorWide)
    (hs : let sc := p.reverse.map (· * scale)
          checkedSignWide sc p.length l * checkedSignWide sc p.length u < 0) :
    ∃ z ∈ Set.Ioo (-(u:ℝ)/denominatorWide) (-(l:ℝ)/denominatorWide), (ofCoeffs p).IsRoot z := by
  let sc := p.reverse.map (· * scale)
  change checkedSignWide sc p.length l * checkedSignWide sc p.length u < 0 at hs
  have hlen : sc.length = p.length := by simp [sc]
  rw [←hlen] at hs
  have hl := checkedSign_specWide sc l (hlu.le.trans hu)
  have hh := checkedSign_specWide sc u hu
  have hd : 0 < (denominatorWide:ℝ) := by norm_num [denominatorWide]
  have hscale : 0 < (scale:ℝ) := by norm_num [scale]
  have hsgn : evalFromWide sc u 0 * evalFromWide sc l 0 < 0 := by
    rcases mul_neg_iff.mp hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact mul_neg_of_neg_of_pos (hh.1.mp h₂) (hl.2.mp h₁)
    · exact mul_neg_of_pos_of_neg (hh.2.mp h₂) (hl.1.mp h₁)
  change evalFromWide (p.reverse.map (· * scale)) u 0 *
    evalFromWide (p.reverse.map (· * scale)) l 0 < 0 at hsgn
  rw [eval_scaledWide,eval_scaledWide] at hsgn
  apply root_in_open_gap (div_lt_div_of_pos_right (neg_lt_neg (Nat.cast_lt.mpr hlu)) hd)
  by_contra! hn
  have hh' := mul_nonneg (mul_self_nonneg (scale:ℝ)) hn
  linarith only [hsgn,hh']


theorem clipped_posWide (br : Brackets) (i : ℕ) : 0 < (clippedWide br i).1 := by simp [clippedWide]
theorem clipped_upperWide (br : Brackets) (i : ℕ) : (clippedWide br i).2 < denominatorWide := by
  have hd : 0 < denominatorWide := by decide
  have h := min_le_left (denominatorWide-1) (slot br i).2
  change min (denominatorWide-1) (slot br i).2 < denominatorWide
  omega


theorem row_enclosesWide {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {r : Record}
    (hp : Represents r.p (E n k)) (hg : rowGeometryWide n r = true) (i : ℕ) (hi : i < n-2) :
    Encloses (normalizedE n k) (fullBoxWide n r.br i) := by
  have hden : 0 < denominatorWide := by decide
  have D : (0:ℝ) < denominatorWide := by exact_mod_cast hden
  simp only [rowGeometryWide,Bool.and_eq_true] at hg
  have one (j : ℕ) (hj : j < half n) :
      let z := clippedWide r.br j
      z.1 < z.2 ∧ ∃ y ∈ Set.Ioo (-(z.2:ℝ)/denominatorWide) (-(z.1:ℝ)/denominatorWide),
          (normalizedE n k).IsRoot y := by
    have hs := every_spec.mp hg.1 j hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
    refine ⟨hs.1,?_⟩
    rw [← represents_quotient hp]
    exact checked_gap_rootWide _ _ _ hs.1 (clipped_upperWide r.br j).le hs.2
  unfold fullBoxWide
  split
  next hf =>
    let z := clippedWide r.br (half n-1-i)
    obtain ⟨hlu,y,hy,hr⟩ := one (half n-1-i) (by omega)
    change y ∈ Set.Ioo (-(z.2:ℝ)/denominatorWide) (-(z.1:ℝ)/denominatorWide) at hy
    have hl : 0 < z.1 := clipped_posWide _ _
    have hu : 0 < z.2 := hl.trans hlu
    refine ⟨hl,hu,y⁻¹,?_,?_⟩
    · have hl' : (0:ℝ) < z.1 := by exact_mod_cast hl
      have hu' : (0:ℝ) < z.2 := by exact_mod_cast hu
      have hneg := div_neg_of_neg_of_pos (neg_neg_of_pos hl') D
      have hneg' := div_neg_of_neg_of_pos (neg_neg_of_pos hu') D
      have hyneg := hy.2.trans hneg
      have lo := (inv_lt_inv_of_neg hneg hyneg).2 hy.2
      have up := (inv_lt_inv_of_neg hyneg hneg').2 hy.1
      change -(denominatorWide:ℝ)/z.1 < y⁻¹ ∧ y⁻¹ < -(denominatorWide:ℝ)/z.2
      simpa [inv_div,neg_div,div_neg] using And.intro lo up
    · apply inverse_quotient_root hk hn _ hr
      exact (hy.2.trans (div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hl)) D)).ne
  next hf =>
    split
    next hnear =>
      obtain ⟨_,y,hy,hr⟩ := one (i-(n-2-half n)) (by dsimp [half] at *; omega)
      exact ⟨hden,hden,y,hy,hr⟩
    next hmid =>
      have hodd : Odd n := ⟨n/2,by dsimp [half] at *; omega⟩
      refine ⟨by decide,by decide, -1,?_, central_quotient_root hk hn hodd⟩
      change -(denominatorWide:ℝ)/(denominatorWide-1:ℕ) < -1 ∧ (-1:ℝ) < -((denominatorWide-1:ℕ):ℝ)/denominatorWide
      have df : 1 < (denominatorWide:ℝ) := by norm_num [denominatorWide]
      rw [Nat.cast_sub (by decide : 1 ≤ denominatorWide),Nat.cast_one]
      constructor
      · apply (div_lt_iff₀ (by linarith)).2; linarith
      · apply (lt_div_iff₀ D).2; linarith


theorem roots_of_recordWide {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {r : Record}
    (hp : Represents r.p (E n k)) (hg : rowGeometryWide n r = true) :
    ∃ a : Fin (n-2) → ℝ, FullRoots (normalizedE n k) a ∧
      ∀ i : Fin (n-2), a i ∈ Set.Ioo (location (fullBoxWide n r.br i).1) (location (fullBoxWide n r.br i).2) := by
  have he := fun i : Fin (n-2) => row_enclosesWide hk hn hp hg i.val i.isLt
  choose a ha hr using fun i => (he i).interior
  have hsteps := (show _ ∧ _ by simpa only [rowGeometryWide,Bool.and_eq_true] using hg).2
  have hm : StrictMono a := by
    apply strict_of_adjacent
    intro i j hij
    have h := every_spec.mp hsteps i (by omega)
    rw [hij] at h
    exact ((ha i).2.trans_le (precedes_order h (he i).rightDen (he j).leftDen)).trans (ha j).1
  have hshape := shape_all_sizes n k hk hn
  exact ⟨a,exhaust_roots hshape.2.2.2.ne_zero hshape.2.2.1 a hm hr,ha⟩


theorem pair_from_records {n k : ℕ} {rows : Array Record}
    (hk : 3 ≤ k) (hn : k ≤ n)
    (pa : Represents (slot rows n).p (E n k))
    (pb : Represents (slot rows (n+1)).p (E (n+1) k))
    (ga : rowGeometryWide n (slot rows n) = true)
    (gb : rowGeometryWide (n+1) (slot rows (n+1)) = true)
    (geo : pairGeometryWide n rows = true) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by

  obtain ⟨a,ha,ha'⟩ := roots_of_recordWide hk (by omega) pa ga
  obtain ⟨b,hb,hb'⟩ := roots_of_recordWide hk (by omega) pb gb
  have hd : n+1-2 = n-2+1 := by omega
  let B := fun j : Fin (n-2+1) => b (Fin.cast hd.symm j)
  have hB : FullRoots (normalizedE (n+1) k) B := fullRoots_cast hd hb
  refine ⟨a,B,ha,hB,?_,?_⟩
  · intro j
    have h := (hb' (Fin.cast hd.symm j)).2
    exact h.trans_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · intro i
    have hab := every_spec.mp geo i i.isLt
    simp only [Bool.and_eq_true] at hab
    have enA := row_enclosesWide hk (by omega) pa ga i i.isLt
    have enB := row_enclosesWide hk (by omega) pb gb i.val (by omega)
    have enC := row_enclosesWide hk (by omega) pb gb (i.val+1) (by omega)
    exact ⟨((hb' (Fin.cast hd.symm i.castSucc)).2.trans_le
      (precedes_order hab.1 enB.rightDen enA.leftDen)).trans (ha' i).1,
      ((ha' i).2.trans_le (precedes_order hab.2 enA.rightDen enC.leftDen)).trans
        (hb' (Fin.cast hd.symm i.succ)).1⟩

theorem model_of_laws {N k : ℕ} {s rows : Array Record} (hseed : seedsValid N s = true)
    (hk : 3 ≤ k) (hr : ∀ j, j ≤ N → rowLaw k j s rows = true) (n : ℕ) (hN : n ≤ N) :
    Represents (slot rows n).p (E n k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := hr n hN
    simp only [rowLaw] at h
    by_cases hz : n=0
    · subst n
      simp only [if_true,beq_iff_eq] at h
      rw [h,empty_row]
      intro i; cases i <;> simp [coeff,coeff_one]
    simp only [if_neg hz] at h
    by_cases hs : n<k
    · simp only [if_pos hs,beq_iff_eq] at h
      rw [h,no_short_row (by omega) hs]
      intro i; simp [coeff]
    simp only [if_neg hs] at h
    by_cases hsmall : n<2*k
    · simp only [if_pos hsmall,beq_iff_eq] at h
      rw [h,single_eq_E (by omega) hsmall]
      exact seeds_model hseed n (by omega) hN
    simp only [if_neg hsmall,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    intro i
    by_cases hi : i < m+1
    · have hc := every_spec.mp h.2 i hi
      simp only [beq_iff_eq,Nat.succ_sub_one,choose_correct] at hc
      have prev := ih m (by omega) (by omega)
      have lag := ih (m+1-k) (by omega) (by omega)
      have cyc := seeds_model hseed k (by omega) (by omega)
      rw [hc,coeff_insertion prev,coeff_convolution cyc lag,insertion_recurrence m k (by omega),
        coeff_add,mul_assoc,coeff_C_mul]
      simp only [coeff_add, mul_assoc, coeff_C_mul]
    · rw [outside_E (by omega) (by omega) (by omega)]
      exact out_of_row (by omega)


end
end LongCycle.Finite.ExtendedStrip
