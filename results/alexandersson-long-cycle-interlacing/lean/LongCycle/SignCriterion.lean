import LongCycle.Orders

noncomputable section
namespace LongCycle
open Polynomial

/-- When the old roots and two exterior points carry alternating signs of the
next row, the latter has one and only one zero in each open gap. -/
theorem pair_of_alternating_values {d : ℕ} {p q : ℝ[X]} (sites : Fin (d+2) → ℝ)
    (hm : StrictMono sites) (htop : sites (Fin.last (d+1)) ≤ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (dp : p.natDegree = d) (dq : q.natDegree = d+1)
    (roots : ∀ i : Fin d, p.IsRoot (sites i.succ.castSucc))
    (signs : ∀ i : Fin (d+1), q.eval (sites i.castSucc)*q.eval (sites i.succ) < 0) :
    StrictNegativePair p q d := by
  let a := fun i : Fin d => sites i.succ.castSucc
  have am : StrictMono a := fun i j hij => hm (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))
  obtain ⟨b,hb,hb'⟩ := fullRoots_from_gaps hq dq (fun i : Fin (d+1) => sites i.castSucc)
    (fun i => sites i.succ) (fun i => hm (Fin.castSucc_lt_succ i))
    (fun i j h => hm.monotone (show i.succ ≤ j.castSucc from (show i.val+1 ≤ j.val from h))) signs
  refine ⟨a,b,exhaust_roots hp dp a am roots,hb,?_,?_⟩
  · intro j
    exact (hb' j).2.trans_le ((hm.monotone (Fin.le_last _)).trans htop)
  · intro i
    exact ⟨(hb' i.castSucc).2,(hb' i.succ).1⟩

end LongCycle
