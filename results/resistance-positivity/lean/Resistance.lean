import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

set_option warningAsError true
set_option maxHeartbeats 3000000

open Finset SimpleGraph
open scoped BigOperators Classical

noncomputable section

namespace Resistance

abbrev V (m ell : ℕ) := (Fin m × Fin 6) ⊕ Fin ell

def port (x : Fin 6) : Bool := x == 4 || x == 5

def moduleEdge (x y : Fin 6) : Bool :=
  ([ (0,1), (1,2), (2,3), (0,4), (1,4), (2,4), (3,4), (1,5), (2,5) ] :
    List (Fin 6 × Fin 6)).contains (x,y)

def relation {m ell : ℕ} : V m ell → V m ell → Prop
  | .inl (i,x), .inl (j,y) => (port x && port y) = true ∨ (i = j ∧ (moduleEdge x y || moduleEdge y x) = true)
  | _, _ => True

def graph (m ell : ℕ) : SimpleGraph (V m ell) where
  Adj u v := u ≠ v ∧ relation u v
  symm := by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases u with ⟨i,x⟩ | i <;> rcases v with ⟨j,y⟩ | j <;> try trivial
    rcases h.2 with hp | ⟨he, hm⟩
    · exact Or.inl (by rwa [Bool.and_comm])
    · exact Or.inr ⟨he.symm, by rwa [Bool.or_comm]⟩
  loopless := fun _ h => h.1 rfl

def modWeight (x : Fin 6) : ℕ := if port x then 2 else if x == 1 || x == 2 then 1 else 0

def weight {m ell : ℕ} : V m ell → ℕ
  | .inl (_,x) => modWeight x
  | .inr _ => 4

def edgeCost {α : Type*} (w : α → ℕ) : Sym2 α → ℕ :=
  Sym2.lift ⟨fun u v => w u + w v, fun u v => Nat.add_comm (w u) (w v)⟩

@[simp] theorem edgeCost_pair {α : Type*} (w : α → ℕ) (u v : α) :
    edgeCost w s(u,v) = w u + w v := rfl

def p2 (x : Fin 6) : Fin 4 := if x == 0 || x == 1 then 0 else if x == 2 || x == 3 then 1 else if x == 4 then 2 else 3
def p3 (x : Fin 6) : Fin 2 := if x == 5 then 1 else 0
def p4 (_ : Fin 6) : Fin 1 := 0

def labels {m ell k : ℕ} (p : Fin 6 → Fin k) : V m ell → (Fin m × Fin k) ⊕ Fin ell
  | .inl (i,x) => .inl (i,p x)
  | .inr u => .inr u

theorem labels_surj {m ell k : ℕ} {p : Fin 6 → Fin k} (h : Function.Surjective p) :
    Function.Surjective (labels (m:=m) (ell:=ell) p) := by
  rintro (⟨i,a⟩ | u)
  · obtain ⟨j,rfl⟩ := h a
    exact ⟨.inl (i,j), rfl⟩
  · exact ⟨.inr u, rfl⟩

theorem p2_surj : Function.Surjective p2 := by
  intro x
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

theorem p3_surj : Function.Surjective p3 := by
  intro x
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨5, rfl⟩

theorem p4_surj : Function.Surjective p4 := by
  intro x
  fin_cases x
  exact ⟨0, rfl⟩

def crosses {α β : Type*} [DecidableEq β] (f : α → β) (e : Sym2 α) : Bool :=
  !(Sym2.map f e).IsDiag

@[simp] theorem crosses_pair {α β : Type*} [DecidableEq β] (f : α → β) (u v : α) :
    crosses f s(u,v) = decide (f u ≠ f v) := by
  simp [crosses]

theorem crossing_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (T : SimpleGraph α) (hc : T.Connected) (f : α → β)
    (hf : Function.Surjective f) :
    Fintype.card β ≤ ((T.edgeFinset.filter (crosses f ·)).card) + 1 := by
  classical
  let S := (T.edgeFinset.filter (crosses f ·)).image (Sym2.map f)
  let H : SimpleGraph β := SimpleGraph.fromEdgeSet ↑S
  have reach {a b : α} (p : T.Walk a b) : H.Reachable (f a) (f b) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab p ih =>
      by_cases h : f a = f b
      · simpa only [h] using ih
      · apply SimpleGraph.Reachable.trans _ ih
        apply Adj.reachable
        change (SimpleGraph.fromEdgeSet (S : Set (Sym2 β))).Adj _ _
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, h⟩
        change s(f a,f b) ∈ S
        apply Finset.mem_image.mpr
        exact ⟨s(a,b), by simp [hab,h], rfl⟩
  have conn : H.Connected := by
    refine { preconnected := ?_, nonempty := ?_ }
    · intro a b
      obtain ⟨u,rfl⟩ := hf a
      obtain ⟨v,rfl⟩ := hf b
      exact reach (hc u v).some
    · obtain ⟨a⟩ := hc.nonempty
      exact ⟨f a⟩
  have bound := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at bound
  calc
    _ ≤ H.edgeFinset.card + 1 := bound
    _ ≤ S.card + 1 := Nat.add_le_add_right (Finset.card_mono (by
      intro e he
      have he' := SimpleGraph.mem_edgeFinset.mp he
      change e ∈ (SimpleGraph.fromEdgeSet (S : Set (Sym2 β))).edgeSet at he'
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
      exact he'.1)) _
    _ ≤ _ := Nat.add_le_add_right Finset.card_image_le _

def indicator {α β : Type*} [DecidableEq β] (f : α → β) (e : Sym2 α) : ℕ :=
  if crosses f e then 1 else 0

theorem sum_indicator {α β : Type*} [DecidableEq β] (f : α → β) (s : Finset (Sym2 α)) :
    ∑ e ∈ s, indicator f e = (s.filter (crosses f ·)).card := by
  classical
  simp [indicator]


theorem cost_bounds_partitions {m ell : ℕ} {u v : V m ell} (h : (graph m ell).Adj u v) :
    1 + indicator (labels p2) s(u,v) + indicator (labels p3) s(u,v) +
      indicator (labels p4) s(u,v) ≤ edgeCost weight s(u,v) := by
  rcases u with ⟨i,x⟩ | i <;> rcases v with ⟨j,y⟩ | j
  · by_cases hij : i = j
    · subst j
      have hn : x ≠ y := fun he => h.1 (by simp [he])
      have hr := h.2
      change (port x && port y) = true ∨ (i = i ∧ (moduleEdge x y || moduleEdge y x) = true) at hr
      fin_cases x <;> fin_cases y <;>
        simp [labels, indicator, p2, p3, p4, weight, modWeight, port, moduleEdge, Fin.reduceFinMk] at hn hr ⊢
    · have hr := h.2
      change (port x && port y) = true ∨ (i = j ∧ (moduleEdge x y || moduleEdge y x) = true) at hr
      simp [hij] at hr
      fin_cases x <;> fin_cases y <;>
        simp [labels, indicator, p2, p3, p4, weight, modWeight, port, hij, Fin.reduceFinMk] at hr ⊢
  · simp [labels, indicator, weight]
  · simp [labels, indicator, weight]
  · simp [labels, indicator, weight]
    split <;> decide

def treeCost {m ell : ℕ} (T : SimpleGraph (V m ell)) : ℕ := by
  classical
  exact ∑ e ∈ T.edgeFinset, edgeCost weight e

theorem cost_lower_bound {m ell : ℕ} (T : SimpleGraph (V m ell))
    (hT : T ≤ graph m ell) (hc : T.Connected) :
    13*m + 4*ell ≤ treeCost T + 4 := by
  classical
  have b1 := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at b1
  have b2 := crossing_bound T hc (labels p2) (labels_surj p2_surj)
  have b3 := crossing_bound T hc (labels p3) (labels_surj p3_surj)
  have b4 := crossing_bound T hc (labels p4) (labels_surj p4_surj)
  rw [← sum_indicator] at b2 b3 b4
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at b1 b2 b3 b4
  have b := Finset.sum_le_sum (s:=T.edgeFinset)
    (f:=fun e => 1 + indicator (labels p2) e + indicator (labels p3) e + indicator (labels p4) e)
    (g:=edgeCost weight) (by
      intro e
      induction e using Sym2.inductionOn
      intro he
      exact cost_bounds_partitions (hT (by simpa using he)))
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at b
  unfold treeCost
  omega

theorem graph74_tree_cost_at_least_160 (T : SimpleGraph (V 12 2))
    (hT : T ≤ graph 12 2) (hc : T.Connected) : 160 ≤ treeCost T := by
  have := cost_lower_bound T hT hc
  omega

#print axioms cost_lower_bound
#print axioms graph74_tree_cost_at_least_160


/-- Convert any strictly descending parent map into a spanning tree. -/
theorem tree_of_parents {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (r : α) (p : α → α) (level : α → ℕ)
    (hlevel : ∀ v ≠ r, level (p v) < level v)
    (hp : ∀ v ≠ r, G.Adj v (p v)) (w : α → ℕ) :
    ∃ T : SimpleGraph α, T ≤ G ∧ T.IsTree ∧
      (∑ e ∈ T.edgeFinset, edgeCost w e) = ∑ v ∈ ({r} : Finset α)ᶜ, (w v + w (p v)) := by
  let D := ({r} : Finset α)ᶜ
  let f (v : α) : Sym2 α := s(v,p v)
  let E := D.image f
  let T : SimpleGraph α := SimpleGraph.fromEdgeSet (E : Set (Sym2 α))
  letI : Fintype T.edgeSet := @SimpleGraph.fintypeEdgeSet α T _ (fun a b => Classical.propDecidable (T.Adj a b))
  have hD {v : α} : v ∈ D ↔ v ≠ r := by simp [D]
  have he' (e : Sym2 α) (he : e ∈ E) : e ∈ G.edgeSet := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact hp _ (hD.mp hv)
  have hE : T.edgeFinset = E := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    change e ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 α))).edgeSet ↔ e ∈ E
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨fun he => he.1, fun he => ⟨he, SimpleGraph.not_isDiag_of_mem_edgeSet _ (he' e he)⟩⟩
  have hinj : Set.InjOn f (D : Set α) := by
    intro u hu v hv he
    change s(u,p u) = s(v,p v) at he
    rcases Sym2.eq_iff.mp he with h | ⟨h1,h2⟩
    · exact h.1
    · have hu' := hlevel u (hD.mp hu)
      have hv' := hlevel v (hD.mp hv)
      rw [h2] at hu'
      rw [← h1] at hv'
      omega
  have hstep {v : α} (hv : v ≠ r) : T.Adj v (p v) := by
    apply (SimpleGraph.fromEdgeSet_adj (E : Set (Sym2 α))).mpr
    exact ⟨Finset.mem_image.mpr ⟨v, hD.mpr hv, rfl⟩, (hp v hv).ne⟩
  have hreach (v : α) : T.Reachable v r := by
    induction v using (measure level).wf.induction with
    | h v ih =>
      by_cases h : v = r
      · rw [h]
      · exact (hstep h).reachable.trans (ih (p v) (hlevel _ h))
  have hconn : T.Connected := { preconnected := fun u v => (hreach u).trans (hreach v).symm, nonempty := ⟨r⟩ }
  have hcard : T.edgeFinset.card + 1 = Fintype.card α := by
    haveI : Nonempty α := ⟨r⟩
    rw [hE, Finset.card_image_of_injOn hinj]
    change D.card + 1 = _
    exact Finset.card_compl_add_card ({r} : Finset α) |>.trans (by simp)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro u v huv
    change s(u,v) ∈ G.edgeSet
    apply he' _
    rw [← hE]
    exact SimpleGraph.mem_edgeFinset.mpr huv
  · apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact hcard
  · change (∑ e ∈ T.edgeFinset, edgeCost w e) = ∑ v ∈ D, (w v + w (p v))
    rw [hE, Finset.sum_image]
    · rfl
    · exact hinj

def root74 : V 12 2 := .inl (0,4)

def parent74 (heavy : Bool) : V 12 2 → V 12 2
  | .inl (i,x) => if x = 0 then .inl (i,4)
                   else if x = 1 then .inl (i,0)
                   else if x = 2 then .inl (i,1)
                   else if x = 3 then .inl (i,2)
                   else if x = 4 then root74
                   else .inl (i,1)
  | .inr u => if heavy && u == 1 then .inr 0 else .inl (0,0)

def level74 : V 12 2 → ℕ
  | .inl (i,x) => if x = 0 then 2
                   else if x = 1 then 3
                   else if x = 2 then 4
                   else if x = 3 then 5
                   else if x = 4 then (if i = 0 then 0 else 1)
                   else 4
  | .inr u => if u = 0 then 3 else 4

theorem parent74_decreases (heavy : Bool) (v : V 12 2) (hv : v ≠ root74) :
    level74 (parent74 heavy v) < level74 v := by
  rcases v with ⟨i,x⟩ | u
  · fin_cases x <;> simp [parent74, level74, root74, Fin.reduceFinMk] at hv ⊢
    all_goals split <;> first | contradiction | decide
  · fin_cases u <;> cases heavy <;> decide

theorem parent74_adj (heavy : Bool) (v : V 12 2) (hv : v ≠ root74) :
    (graph 12 2).Adj v (parent74 heavy v) := by
  rcases v with ⟨i,x⟩ | u
  · fin_cases x <;> simp [graph, parent74, root74, relation, moduleEdge, port,
      Fin.reduceFinMk] at hv ⊢
    exact hv
  · fin_cases u <;> cases heavy <;>
      simp [graph, parent74, relation]

theorem graph74_has_tree (heavy : Bool) : ∃ T : SimpleGraph (V 12 2),
    T ≤ graph 12 2 ∧ T.IsTree ∧ treeCost T = (if heavy then 164 else 160) := by
  have ⟨T, hT, ht, hc⟩ := tree_of_parents (graph 12 2) root74 (parent74 heavy)
    level74 (parent74_decreases heavy) (parent74_adj heavy) weight
  refine ⟨T, hT, ht, hc.trans ?_⟩
  cases heavy <;> decide

theorem graph74_total_vertex_weight : (∑ v : V 12 2, weight v) = 80 := by decide

/-- An exact MST optimum, with a second spanning tree strictly above twice the vertex weight. -/
theorem graph74_weighted_obstruction :
    (∀ T : SimpleGraph (V 12 2), T ≤ graph 12 2 → T.IsTree →
      2 * (∑ v : V 12 2, weight v) ≤ treeCost T) ∧
    (∃ T : SimpleGraph (V 12 2), T ≤ graph 12 2 ∧ T.IsTree ∧
      treeCost T = 2 * (∑ v : V 12 2, weight v)) ∧
    (∃ T : SimpleGraph (V 12 2), T ≤ graph 12 2 ∧ T.IsTree ∧
      2 * (∑ v : V 12 2, weight v) < treeCost T) := by
  rw [graph74_total_vertex_weight]
  refine ⟨fun T ht htree => graph74_tree_cost_at_least_160 T ht htree.isConnected,
    graph74_has_tree false, ?_⟩
  obtain ⟨T, ht, htree, hcost⟩ := graph74_has_tree true
  exact ⟨T, ht, htree, by rw [hcost]; decide⟩

#print axioms graph74_weighted_obstruction
#print axioms graph74_has_tree


/-- The surviving vertices of the displayed cut are precisely x, t, and b in each module. -/
def cutSurvivor {m ell : ℕ} (a : Fin m × Fin 3) : V m ell :=
  .inl (a.1, if a.2 = 0 then 0 else if a.2 = 1 then 3 else 5)

def displayedCut (m ell : ℕ) : Finset (V m ell) :=
  (Finset.univ.image (cutSurvivor (m:=m) (ell:=ell)))ᶜ

def cutLabel {m : ℕ} (a : Fin m × Fin 3) : (Fin m × Fin 2) ⊕ Unit :=
  if a.2 = 0 then .inl (a.1,0) else if a.2 = 1 then .inl (a.1,1) else .inr ()

theorem cutSurvivor_inj {m ell : ℕ} : Function.Injective (cutSurvivor (m:=m) (ell:=ell)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  fin_cases x <;> fin_cases y <;>
    simp [cutSurvivor, Fin.reduceFinMk] at h ⊢ <;> exact h

theorem displayedCut_size {m ell : ℕ} : (displayedCut m ell).card = 3*m+ell := by
  rw [displayedCut, Finset.card_compl, Finset.card_image_of_injective _ cutSurvivor_inj]
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The induced graph on the complement, written on its explicit survivor enumeration. -/
def cutGraph (m ell : ℕ) : SimpleGraph (Fin m × Fin 3) :=
  (graph m ell).comap cutSurvivor

theorem cut_adj_label {m ell : ℕ} {a b : Fin m × Fin 3} (h : (cutGraph m ell).Adj a b) :
    cutLabel a = cutLabel b := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  fin_cases x <;> fin_cases y <;>
    simp [cutGraph, cutSurvivor, graph, relation, cutLabel, moduleEdge, port,
      Fin.reduceFinMk] at h ⊢

theorem cut_label_reach {m ell : ℕ} {a b : Fin m × Fin 3} (h : cutLabel a = cutLabel b) :
    (cutGraph m ell).Reachable a b := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  fin_cases x <;> fin_cases y <;> simp [cutLabel, Fin.reduceFinMk] at h
  · subst j
    exact SimpleGraph.Reachable.refl _
  · subst j
    exact SimpleGraph.Reachable.refl _
  · by_cases hij : i = j
    · subst j
      exact SimpleGraph.Reachable.refl _
    · apply Adj.reachable
      simp [cutGraph, cutSurvivor, graph, relation, port, hij, Fin.reduceFinMk]

theorem cutLabel_surj {m : ℕ} [NeZero m] : Function.Surjective (cutLabel (m:=m)) := by
  rintro (⟨i,t⟩ | t)
  · fin_cases t
    · exact ⟨(i,0), rfl⟩
    · exact ⟨(i,1), rfl⟩
  · cases t
    exact ⟨(0,2), rfl⟩

/-- The displayed cut has exactly 2m+1 connected components when m is positive. -/
theorem displayedCut_components {m ell : ℕ} [NeZero m] :
    Nat.card ((cutGraph m ell).ConnectedComponent) = 2*m+1 := by
  let f : (cutGraph m ell).ConnectedComponent → (Fin m × Fin 2) ⊕ Unit :=
    SimpleGraph.ConnectedComponent.lift cutLabel (by
      intro a b p hp
      clear hp
      induction p with
      | nil => rfl
      | cons h p ih => exact (cut_adj_label h).trans ih)
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      induction x, y using SimpleGraph.ConnectedComponent.ind₂ with
      | h a b =>
        intro h
        exact SimpleGraph.ConnectedComponent.sound (cut_label_reach h)
    · intro x
      obtain ⟨v,hv⟩ := cutLabel_surj x
      exact ⟨(cutGraph m ell).connectedComponentMk v, hv⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  omega

#print axioms displayedCut_size
#print axioms displayedCut_components

end Resistance
