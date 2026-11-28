import Mathlib.Tactic.Linarith

/-! Local arguments from Sections 1.1 and 1.2, parameterized by an ordered field
(in particular, valid for real edge lengths). No global metric-tree induction is assumed. -/
namespace FractionalTwig

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Numeric part of closed-neighborhood dominance, for three projections on the
root-to-deepest-mark path. The last two hypotheses express the two LCA cases. -/
theorem projection_dominance
    (Dx Dy Dz Dw hy hz hw dyw dzw : K)
    (hdeep : Dw ≤ Dx) (horder : Dy ≤ Dz)
    (hxy : Dy + Dx - 2 * hy ≤ 1) (hxz : Dz + Dx - 2 * hz ≤ 1)
    (hzw : dzw ≤ 1)
    (hhigh : min hy hz ≤ hw → dyw ≤ Dy + Dw - 2 * min hy hz)
    (hlow : hw < min hy hz →
      dyw = Dy + Dw - 2 * hw ∧ dzw = Dz + Dw - 2 * hw) : dyw ≤ 1 := by
  by_cases h : min hy hz ≤ hw
  · specialize hhigh h
    rcases le_total hy hz with h' | h'
    · rw [min_eq_left h'] at hhigh
      linarith
    · rw [min_eq_right h'] at hhigh
      linarith
  · obtain ⟨h1, h2⟩ := hlow (lt_of_not_ge h)
    linarith

/-- Old twig: u--a--w--b--z, w--g--p, p--α--x and p--β--y. -/
structure Old (K : Type*) where
  a : K
  b : K
  g : K
  α : K
  β : K

def Old.cost (t : Old K) := t.a + t.g + t.α + t.β + t.b
def Old.dy (t : Old K) := t.a + t.g + t.β
def Old.dz (t : Old K) := t.a + t.b
def Old.yz (t : Old K) := t.β + t.g + t.b

/-- Nonnegative edge lengths, expensive single deletion, and the three edge bounds.
The bound involving a follows from an outside neighbor reaching through u. -/
structure Admissible (t : Old K) : Prop where
  a0 : 0 ≤ t.a
  b0 : 0 ≤ t.b
  g0 : 0 ≤ t.g
  α0 : 0 ≤ t.α
  β0 : 0 ≤ t.β
  expensiveX : 1 / 2 < t.α
  xyBound : t.α + t.β ≤ 1
  xzBound : t.α + t.g + t.b ≤ 1
  outsideBound : t.α + t.g + t.a ≤ 1

/-- New twig is rooted at u, with a common stem and two pendant arms. -/
structure New (K : Type*) where
  stem : K
  yArm : K
  zArm : K

def New.cost (r : New K) := r.stem + r.yArm + r.zArm
def New.dy (r : New K) := r.stem + r.yArm
def New.dz (r : New K) := r.stem + r.zArm
def New.yz (r : New K) := r.yArm + r.zArm

def rebuild (t : Old K) : New K :=
  let s := (t.dy + t.dz - 1) / 2
  ⟨s, t.dy - s, t.dz - s⟩

theorem rebuild_spec (t : Old K) (h : Admissible t) (hex : 3 / 2 < t.cost) :
    0 < (rebuild t).stem ∧ 0 ≤ (rebuild t).yArm ∧ 0 ≤ (rebuild t).zArm ∧
    (rebuild t).dy = t.dy ∧ (rebuild t).dz = t.dz ∧ (rebuild t).yz = 1 ∧
    t.cost - (rebuild t).cost ≤ 1 / 2 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _⟩
  dsimp [rebuild, Old.cost, Old.dy, Old.dz, New.cost, New.dy, New.dz, New.yz] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

inductive Mark (V : Type*) where
  | old : V → Mark V
  | y : Mark V
  | z : Mark V

/-- Pairwise path sums after attaching a two-terminal twig. baseDist is the
distance between marks in the remaining hull; toRoot measures distance to u. -/
def attachDist {V : Type*} (baseDist : V → V → K) (toRoot : V → K)
    (dy dz yz : K) : Mark V → Mark V → K
  | .old v, .old w => baseDist v w
  | .old v, .y | .y, .old v => toRoot v + dy
  | .old v, .z | .z, .old v => toRoot v + dz
  | .y, .z | .z, .y => yz
  | .y, .y | .z, .z => 0

/-- All surviving edge constraints are preserved, for an arbitrary specified graph.
No adjacency of y,z is needed. -/
theorem rebuild_edges {V : Type*} (baseDist : V → V → K) (toRoot : V → K)
    (E : Mark V → Mark V → Prop) (t : Old K)
    (h : Admissible t) (hex : 3 / 2 < t.cost)
    (bound : ∀ v w, E v w → attachDist baseDist toRoot t.dy t.dz t.yz v w ≤ 1) :
    let r := rebuild t
    ∀ v w, E v w → attachDist baseDist toRoot r.dy r.dz r.yz v w ≤ 1 := by
  obtain ⟨_, _, _, hdy, hdz, hyz, _⟩ := rebuild_spec t h hex
  dsimp only
  rw [hdy, hdz, hyz]
  intro v w e
  have hb := bound v w e
  cases v <;> cases w <;> first | exact hb | exact le_rfl

/-- Either triple deletion is affordable, or removing x and rebuilding y,z lifts
the induction bound on the new tree to the desired bound on the original one.
Here n is the original mark count as a scalar and L is the surviving hull length. -/
theorem hard_case_induction (t : Old K) (h : Admissible t) (L n : K) :
    (t.cost ≤ 3 / 2 ∧ (L ≤ (n - 3) / 2 → L + t.cost ≤ n / 2)) ∨
    (3 / 2 < t.cost ∧
      (L + (rebuild t).cost ≤ (n - 1) / 2 → L + t.cost ≤ n / 2)) := by
  rcases le_or_gt t.cost (3 / 2) with cheap | expensive
  · exact Or.inl ⟨cheap, by intro _; linarith⟩
  · obtain ⟨_, _, _, _, _, _, hloss⟩ := rebuild_spec t h expensive
    exact Or.inr ⟨expensive, by intro _; linarith⟩

#print axioms projection_dominance
#print axioms rebuild_spec
#print axioms rebuild_edges
#print axioms hard_case_induction

end FractionalTwig
