import LongCycle.RetainedPairErrors

noncomputable section
namespace LongCycle
open Real Complex
open scoped BigOperators

/-- A finite symmetric pole set containing the principal pair admits an
exact disjoint reindexing by positive secondary ordinates. -/
theorem principal_and_secondary_reindex (D : Finset ℤ) (h0 : 0∈D) (h1 : 1∈D)
    (symm : ∀ j : ℕ, -((j+1:ℕ):ℤ)∈D ↔ ((j+1:ℕ):ℤ)+1∈D) :
    ∃ S : Finset ℕ, (∀ i : ℕ, i∈S ↔ -((i+1:ℕ):ℤ)∈D) ∧
      ∀ F : ℤ → ℂ, ∑ d ∈ D, F d = F 0+F 1+
        ∑ i ∈ S, (F (-((i+1:ℕ):ℤ)) + F (((i+1:ℕ):ℤ)+1)) := by
  classical
  let a (i : ℕ) : ℤ := -((i+1:ℕ):ℤ)
  let b (i : ℕ) : ℤ := ((i+1:ℕ):ℤ)+1
  let S := (D.filter (fun j => j < 0)).image (fun j => j.natAbs-1)
  have rep (j : ℤ) (hj : j < 0) : a (j.natAbs-1)=j := by dsimp [a];omega
  have mem (i : ℕ) : i∈S ↔ a i∈D := by
    simp only [S,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨j,⟨hd,hj⟩,rfl⟩
      simpa only [rep j hj] using hd
    · intro h
      refine ⟨a i,⟨h,by dsimp [a];omega⟩,by dsimp [a];omega⟩
  have mem' (i : ℕ) : i∈S ↔ b i∈D := (mem i).trans (symm i)
  have decomp : D = ({0,1} : Finset ℤ) ∪ (S.image a ∪ S.image b) := by
    ext j
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image]
    constructor
    · intro h
      by_cases hz : j=0
      · exact Or.inl (Or.inl hz)
      by_cases ho : j=1
      · exact Or.inl (Or.inr ho)
      by_cases hj : j < 0
      · exact Or.inr (Or.inl ⟨j.natAbs-1,(mem _).mpr (by simpa only [rep j hj] using h),rep j hj⟩)
      · have ej : b (j.toNat-2)=j := by dsimp [b];omega
        exact Or.inr (Or.inr ⟨j.toNat-2,(mem' _).mpr (by simpa only [ej] using h),ej⟩)
    · rintro ((rfl|rfl)|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact h0
      · exact h1
      · exact (mem _).mp hi
      · exact (mem' _).mp hi
  have ab : Disjoint (S.image a) (S.image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro j h h'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp h'
    dsimp [a,b] at e;omega
  have disj : Disjoint ({0,1} : Finset ℤ) (S.image a ∪ S.image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases Finset.mem_union.mp h with v|v
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp v
      dsimp [a] at hj;omega
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp v
      dsimp [b] at hj;omega
  refine ⟨S,mem,?_⟩
  intro F
  rw [decomp,Finset.sum_union disj,Finset.sum_union ab,Finset.sum_image (s:=S) (g:=a) (by
    intro i _ j _ e;dsimp [a] at e;omega),Finset.sum_image (s:=S) (g:=b) (by
    intro i _ j _ e;dsimp [b] at e;omega),Finset.sum_add_distrib]
  simp [a,b]

/-- Weighted secondary bounds for the actual difference between the sum over
a symmetric integer cutoff and the two principal residues. -/
theorem symmetric_pole_errors {m n : ℕ} {s V : ℝ} (hs : 0≤s) (D : Finset ℤ)
    (h0 : 0∈D) (h1 : 1∈D)
    (symm : ∀ j : ℕ, -((j+1:ℕ):ℤ)∈D ↔ ((j+1:ℕ):ℤ)+1∈D)
    (weighted : ∀ S : Finset ℕ, (∀ i ∈ S, -((i+1:ℕ):ℤ) ∈ D) →
      ∑ i ∈ S, (2*(i:ℝ)+3)*
        (‖poleAmplitude (m+1) s (-((i+1:ℕ):ℤ))‖/‖poleAmplitude (m+1) s 0‖)*
        (‖pole s 0‖/‖pole s (-((i+1:ℕ):ℤ))‖)^n ≤ V) :
    let T (a : ℕ) := ∑ d ∈ D, poleResidueTerm a (m+1) s d
    let H := 2*‖poleAmplitude (m+1) s 0‖
    let θ := principalAngle s
    ‖T n-principalContribution n m s‖ ≤ H*V ∧
    ‖(T (n+1)-(Real.cos θ:ℂ)*T n)-
      (principalContribution (n+1) m s-(Real.cos θ:ℂ)*principalContribution n m s)‖ ≤
      H*Real.sin θ*V := by
  obtain ⟨S,mem,sum⟩ := principal_and_secondary_reindex D h0 h1 symm
  have h := secondary_pair_errors_of_sum hs S (weighted S (fun i hi => (mem i).mp hi))
  have eqn (a : ℕ) : ∑ d ∈ D, poleResidueTerm a (m+1) s d =
      principalContribution a m s + secondaryPairSum S a (m+1) s := sum _
  dsimp only
  rw [eqn,eqn,add_sub_cancel_left]
  constructor
  · exact h.1
  · convert h.2 using 2;ring

/-- Uniform estimate for the exact set chosen by the exponentially tilted
cutoff after retaining the principal conjugate pair. -/
theorem retained_integer_pole_errors {m n : ℕ} {s : ℝ} (hm : 10≤m) (hn : 256≤n)
    (hs : 0≤s) (hsn : s≤3*Real.sqrt n) (D : Finset ℤ)
    (hD : ∀ i : ℤ, i∈D ↔ 1 < ‖poleMultiplier s i‖*Real.exp (1/(2*((m:ℝ)+1)))) :
    let T (a : ℕ) := ∑ d ∈ D, poleResidueTerm a (m+1) s d
    let H := 2*‖poleAmplitude (m+1) s 0‖
    let θ := principalAngle s
    ‖T n-principalContribution n m s‖ ≤ H*(21/50) ∧
    ‖(T (n+1)-(Real.cos θ:ℂ)*T n)-
      (principalContribution (n+1) m s-(Real.cos θ:ℂ)*principalContribution n m s)‖ ≤
      H*Real.sin θ*(21/50) := by
  have ep : 1 < Real.exp (1/(2*((m:ℝ)+1))) := Real.one_lt_exp_iff.mpr (by positivity)
  have un : ‖poleMultiplier s 0‖=1 := by simp [poleMultiplier,(norm_pos_iff.mpr (pole_ne_zero s 0)).ne']
  have h0 := (hD 0).mpr (by simpa only [un,one_mul] using ep)
  have e1 : ‖poleMultiplier s 0‖=‖poleMultiplier s 1‖ := by simpa only [Nat.cast_zero,neg_zero,zero_add] using transition_norm_symm s 0
  have h1 := (hD 1).mpr (by simpa only [←e1,un,one_mul] using ep)
  apply symmetric_pole_errors hs D h0 h1
  · intro i
    rw [hD,hD,transition_norm_symm]
  · intro S hS
    apply retained_secondary_sum hm hn hs hsn S
    intro i hi
    have h := (hD _).mp (hS i hi)
    rw [poleMultiplier,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at h
    rw [Real.exp_neg,←one_div]
    exact ((div_lt_iff₀ (Real.exp_pos _)).mpr h).le

end LongCycle
