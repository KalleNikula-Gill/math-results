import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-! Two-toughness expressed via separated, occupied color classes. A component
count is at least k exactly when such a coloring with k occupied colors exists:
a color is constant on paths, and conversely one can color each component
separately. The equivalence is checked below using quotient components. -/
namespace SafeDeletion

variable {V : Type*} [DecidableEq V]

def Witness (live : V → Prop) (E : V → V → Prop) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ i < k, ∃ v, live v ∧ f v = i) ∧
  (∀ v w, live v → live w → E v w → f v = f w)

def Tough (live : V → Prop) (E : V → V → Prop) : Prop :=
  ∀ (S : Finset V), (∀ v ∈ S, live v) → ∀ k, 2 ≤ k → ∀ f,
    Witness (fun v => live v ∧ v ∉ S) E k f → 2 * k ≤ S.card


/-- For live vertices this quotient is the set of connected components of the
induced undirected graph: two vertices are identified by the equivalence closure
of surviving edges. Dead vertices form extra isolated classes but cannot be
chosen as representatives in `HasComponents`. -/
def componentRel (live : V → Prop) (E : V → V → Prop) : Setoid V :=
  Relation.EqvGen.setoid (fun v w => live v ∧ live w ∧ E v w)

def HasComponents (live : V → Prop) (E : V → V → Prop) (k : ℕ) : Prop :=
  ∃ rep : Fin k → V, (∀ i, live (rep i)) ∧
    Function.Injective (fun i => Quotient.mk (componentRel live E) (rep i))

omit [DecidableEq V] in
theorem colors_iff_components (live : V → Prop) (E : V → V → Prop) (k : ℕ) :
    (∃ f, Witness live E k f) ↔ HasComponents live E k := by
  classical
  constructor
  · rintro ⟨f, hit, mono⟩
    choose rep hr using (fun i : Fin k => hit i.val i.isLt)
    refine ⟨rep, fun i => (hr i).1, ?_⟩
    let fQ := Quotient.lift (s := componentRel live E) f (by
      intro v w h
      change Relation.EqvGen (fun a b => live a ∧ live b ∧ E a b) v w at h
      induction h with
      | rel a b hab => exact mono a b hab.1 hab.2.1 hab.2.2
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh)
    intro i j hij
    have heq : f (rep i) = f (rep j) := congrArg fQ hij
    exact Fin.ext ((hr i).2.symm.trans (heq.trans (hr j).2))
  · rintro ⟨rep,liveRep,inj⟩
    let q := fun v => Quotient.mk (componentRel live E) v
    let color := fun c : Quotient (componentRel live E) =>
      if h : ∃ i : Fin k, q (rep i) = c then (Classical.choose h).val else k
    refine ⟨fun v => color (q v), ?_, ?_⟩
    · intro i hi
      let j : Fin k := ⟨i,hi⟩
      have h : ∃ z : Fin k, q (rep z) = q (rep j) := ⟨j,rfl⟩
      refine ⟨rep j, liveRep j, ?_⟩
      dsimp only [color]
      rw [dif_pos h]
      exact congrArg Fin.val (inj (Classical.choose_spec h))
    · intro v w hv hw vw
      exact congrArg color (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hv,hw,vw⟩))

def ComponentTough (live : V → Prop) (E : V → V → Prop) : Prop :=
  ∀ (S : Finset V), (∀ v ∈ S, live v) → ∀ k, 2 ≤ k →
    HasComponents (fun v => live v ∧ v ∉ S) E k → 2 * k ≤ S.card

omit [DecidableEq V] in
theorem tough_iff_componentTough (live : V → Prop) (E : V → V → Prop) :
    Tough live E ↔ ComponentTough live E := by
  constructor
  · intro h S hs k hk hc
    obtain ⟨f,hf⟩ := (colors_iff_components _ _ _).2 hc
    exact h S hs k hk f hf
  · intro h S hs k hk f wf
    exact h S hs k hk ((colors_iff_components _ _ _).1 ⟨f,wf⟩)

theorem safe_delete (E : V → V → Prop) (sym : ∀ v w, E v w → E w v)
    (x : V) (Y : Finset V) (hx : x ∉ Y) (hY : Y.card ≤ 2)
    (simplicial : ∀ v w, E x v → E x w → v = w ∨ E v w)
    (bottom : ∀ z, z ∉ insert x Y → E x z →
      ∀ y ∈ Y, ∀ w, E y w → z = w ∨ E z w)
    (tough : Tough (fun _ => True) E) :
    Tough (fun v => v ∉ insert x Y) E := by
  classical
  let R := insert x Y
  intro S hS k hk f hf
  change ∀ v ∈ S, v ∉ R at hS
  change Witness (fun v => v ∉ R ∧ v ∉ S) E k f at hf
  obtain ⟨hit, mono⟩ := hf
  by_cases hn : ∃ z, z ∉ R ∧ z ∉ S ∧ E x z
  · obtain ⟨z, zr, zs, xz⟩ := hn
    let g := fun v => if v ∈ R then f z else f v
    have joinColor : ∀ v w, v ∈ R → w ∉ R → w ∉ S → E v w → f z = f w := by
      intro v w vr wr ws vw
      have eqOr : z = w ∨ E z w := by
        rcases Finset.mem_insert.mp vr with rfl | vy
        · exact simplicial z w xz vw
        · exact bottom z zr xz v vy w vw
      rcases eqOr with rfl | zw
      · rfl
      · exact mono z w ⟨zr,zs⟩ ⟨wr,ws⟩ zw
    apply tough S (by simp) k hk g
    constructor
    · intro i hi
      obtain ⟨v, ⟨vr,vs⟩, fv⟩ := hit i hi
      exact ⟨v, ⟨trivial,vs⟩, by simpa [g,vr] using fv⟩
    · intro v w hv hw vw
      by_cases vr : v ∈ R <;> by_cases wr : w ∈ R
      · simp [g, vr, wr]
      · simpa [g,vr,wr] using joinColor v w vr wr hw.2 vw
      · simpa [g,vr,wr] using (joinColor w v wr vr hv.2 (sym v w vw)).symm
      · simpa [g,vr,wr] using mono v w ⟨vr,hv.2⟩ ⟨wr,hw.2⟩ vw
  · have xs : x ∉ S := fun h => hS x h (Finset.mem_insert_self ..)
    let g := fun v => if v = x then k else f v
    have hnew : Witness (fun v => True ∧ v ∉ S ∪ Y) E (k+1) g := by
      constructor
      · intro i hi
        rcases Nat.lt_or_ge i k with ik | ki
        · obtain ⟨v, ⟨vr,vs⟩, fv⟩ := hit i ik
          have vx : v ≠ x := fun h => vr (h ▸ Finset.mem_insert_self ..)
          have vy : v ∉ Y := fun h => vr (Finset.mem_insert_of_mem h)
          exact ⟨v, ⟨trivial, by simp [vs,vy]⟩, by simpa [g,vx] using fv⟩
        · have eq : i = k := by omega
          exact ⟨x, ⟨trivial,by simp [xs,hx]⟩, by simp [g,eq]⟩
      · intro v w hv hw vw
        have splitLive : ∀ u, u ∉ S ∪ Y → u ≠ x → u ∉ R ∧ u ∉ S := by
          intro u hu ux
          simp only [Finset.mem_union, not_or] at hu
          exact ⟨by simpa [R,ux] using hu.2, hu.1⟩
        by_cases vx : v = x <;> by_cases wx : w = x
        · simp [g,vx,wx]
        · subst v
          obtain ⟨wr,ws⟩ := splitLive w hw.2 wx
          exact (hn ⟨w,wr,ws,vw⟩).elim
        · subst w
          obtain ⟨vr,vs⟩ := splitLive v hv.2 vx
          exact (hn ⟨v,vr,vs,sym _ _ vw⟩).elim
        · simpa [g,vx,wx] using mono v w (splitLive v hv.2 vx) (splitLive w hw.2 wx) vw
    have bound := tough (S ∪ Y) (by simp) (k+1) (by omega) g hnew
    have card := Finset.card_union_le S Y
    omega

theorem component_safe_delete (E : V → V → Prop) (sym : ∀ v w, E v w → E w v)
    (x : V) (Y : Finset V) (hx : x ∉ Y) (hY : Y.card ≤ 2)
    (simplicial : ∀ v w, E x v → E x w → v = w ∨ E v w)
    (bottom : ∀ z, z ∉ insert x Y → E x z →
      ∀ y ∈ Y, ∀ w, E y w → z = w ∨ E z w)
    (tough : ComponentTough (fun _ => True) E) :
    ComponentTough (fun v => v ∉ insert x Y) E :=
  (tough_iff_componentTough _ _).1 <| safe_delete E sym x Y hx hY simplicial bottom
    ((tough_iff_componentTough _ _).2 tough)

#print axioms colors_iff_components
#print axioms safe_delete
#print axioms component_safe_delete
end SafeDeletion
