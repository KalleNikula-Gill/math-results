import LongCycle.RootSigns
import LongCycle.Model
import Mathlib.Algebra.Polynomial.Div

noncomputable section
open Polynomial
open scoped BigOperators

namespace LongCycle

/-- An increasing list that accounts for every zero with its multiplicity. -/
def FullRoots {d : ℕ} (p : ℝ[X]) (r : Fin d → ℝ) : Prop :=
  p ≠ 0 ∧ p.natDegree = d ∧ StrictMono r ∧
    p.roots = (Finset.univ : Finset (Fin d)).val.map r

/-- The row of higher degree supplies both ends of the chain. -/
def StrictNegativePair (p q : ℝ[X]) (d : ℕ) : Prop :=
  ∃ (a : Fin d → ℝ) (b : Fin (d+1) → ℝ),
    FullRoots p a ∧ FullRoots q b ∧
    (∀ j, b j < 0) ∧ ∀ i, b i.castSucc < a i ∧ a i < b i.succ

def realE (n k : ℕ) : ℝ[X] := (E n k).map (Int.castRingHom ℝ)
def normalizedE (n k : ℕ) : ℝ[X] := (realE n k).divX

/-- The strengthened conjecture, on permutations with all cycles long.
The two nonzero constant coefficients of the quotients assert simplicity at zero. -/
def Alexandersson : Prop :=
  ∀ k n : ℕ, 3 ≤ k → k ≤ n →
    realE n k = X * normalizedE n k ∧ realE (n+1) k = X * normalizedE (n+1) k ∧
    (normalizedE n k).coeff 0 = 1 ∧ (normalizedE (n+1) k).coeff 0 = 1 ∧
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2)

theorem exhaust_roots {d : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree = d)
    (r : Fin d → ℝ) (hm : StrictMono r) (hr : ∀ i, p.IsRoot (r i)) : FullRoots p r := by
  classical
  refine ⟨hp,hd,hm,?_⟩
  let f : Fin d ↪ ℝ := ⟨r,hm.injective⟩
  let s := Finset.univ.map f
  have hsub : s.val ≤ p.roots := by
    apply (Multiset.le_iff_subset s.nodup).2
    intro a ha
    rcases Finset.mem_map.mp (show a ∈ Finset.univ.map f from ha) with ⟨i,_,rfl⟩
    exact (Polynomial.mem_roots hp).mpr (hr i)
  have heq : s.val = p.roots := Multiset.eq_of_le_of_card_le hsub (by
    calc
      _ ≤ p.natDegree := p.card_roots'
      _ = s.val.card := by simp [s,hd])
  exact heq.symm

theorem fullRoots_from_gaps {d : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree = d)
    (l u : Fin d → ℝ) (hlu : ∀ i, l i < u i) (hord : ∀ i j, i < j → u i ≤ l j)
    (hs : ∀ i, p.eval (l i) * p.eval (u i) < 0) :
    ∃ r : Fin d → ℝ, FullRoots p r ∧ ∀ i, r i ∈ Set.Ioo (l i) (u i) := by
  choose r h₁ h₂ using fun i => root_in_open_gap (hlu i) (hs i)
  have hm : StrictMono r := fun i j hij => ((h₁ i).2.trans_le (hord i j hij)).trans (h₁ j).1
  exact ⟨r,exhaust_roots hp hd r hm h₂,h₁⟩

theorem strictPair_from_gaps {d : ℕ} {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (dp : p.natDegree = d) (dq : q.natDegree = d+1)
    (l u : Fin d → ℝ) (L U : Fin (d+1) → ℝ)
    (hpwidth : ∀ i, l i < u i) (hqwidth : ∀ j, L j < U j)
    (ph : ∀ i j, i < j → u i ≤ l j) (qh : ∀ i j, i < j → U i ≤ L j)
    (negative : ∀ j, U j ≤ 0)
    (alt : ∀ i, U i.castSucc ≤ l i ∧ u i ≤ L i.succ)
    (pSign : ∀ i, p.eval (l i) * p.eval (u i) < 0)
    (qSign : ∀ j, q.eval (L j) * q.eval (U j) < 0) : StrictNegativePair p q d := by
  obtain ⟨a,ha,ha'⟩ := fullRoots_from_gaps hp dp l u hpwidth ph pSign
  obtain ⟨b,hb,hb'⟩ := fullRoots_from_gaps hq dq L U hqwidth qh qSign
  exact ⟨a,b,ha,hb, fun j => (hb' j).2.trans_le (negative j),
    fun i => ⟨((hb' i.castSucc).2.trans_le (alt i).1).trans (ha' i).1,
      ((ha' i).2.trans_le (alt i).2).trans (hb' i.succ).1⟩⟩

end LongCycle
