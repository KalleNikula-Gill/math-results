import CrimSix
set_option warningAsError true
namespace CrimSix
namespace Hook
open Letter
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev DFA (n : Nat) := Fin n → Letter → Fin n
def run {n} (t : DFA n) (q : Fin n) : Word → Fin n
| [] => q
| b::w => run t (t q b) w
def hit {n} (t : DFA n) (acc : Fin n → Bool) (q : Fin n) (w : Word) := acc (run t q w)
def bits {n} (m : Nat) (q : Fin n) := m.testBit q.val
def scan' {k} (step : Fin k → Letter → Fin k) (init : Fin k) : Word → Fin k
| [] => init
| b::w => step (scan' step init w) b
theorem verify {n k} (t : DFA n) (a : Fin n → Bool) (step : Fin k → Letter → Fin k)
 (init : Fin k) (g d : Fin k → Nat)
 (g0 : ∀ q, bits (g init) q = a q) (d0 : ∀ q : Fin n, bits (d init) q = false)
 (gt : ∀ s b q, bits (g (step s b)) q = bits (g s) (t q b))
 (dt : ∀ s b (q : Fin n), bits (d (step s b)) q = (bits (g s) q || bits (d s) (t q b))) (w : Word) (q : Fin n) :
 (bits (g (scan' step init w)) q = hit t a q w) ∧
 (bits (d (scan' step init w)) q = true ↔ ∃ v, Delete w v ∧ hit t a q v = true) := by
 induction w generalizing q with
 | nil =>
   refine ⟨g0 q,?_⟩
   simp only [scan',d0,Bool.false_eq_true,false_iff]
   rintro ⟨v,h,_⟩; cases h
 | cons b w ih =>
   refine ⟨(gt _ _ _).trans (ih _).1,?_⟩
   rw [scan',dt,Bool.or_eq_true,(ih _).1,(ih _).2]
   constructor
   · rintro (h|⟨v,hd,h⟩)
     · exact ⟨_,.head ..,h⟩
     · exact ⟨_,.tail _ hd,h⟩
   · rintro ⟨v,hd,h⟩
     cases hd with
     | head => exact Or.inl h
     | tail b hd => exact Or.inr ⟨_,hd,h⟩
end Hook
end CrimSix
namespace CrimSix.Hook
open Letter
theorem trim_hit {n} (t : DFA n) (a : Fin n → Bool) (q : Fin n)
 (h : ∀ p, a (t p H) = a p) (w : Word) : hit t a q (trimR w) = hit t a q w := by
 induction w generalizing q with
 | nil => rfl
 | cons b w ih =>
   cases b with
   | V => exact ih _
   | H =>
     cases he : trimR w with
     | nil =>
       have hh := ih (t q H)
       rw [he] at hh
       simp only [trimR,he]
       change a q = hit t a (t q H) w
       exact (h q).symm.trans hh
     | cons x xs => simpa only [trimR,he,hit,run] using ih (t q H)
theorem norm_hit {n} (t : DFA n) (a : Fin n → Bool) (q : Fin n)
 (h : ∀ p, a (t p H) = a p) (hz : t q V = q) (w : Word) :
 hit t a q (norm w) = hit t a q w := by
 have left (v : Word) : hit t a q (trimL v) = hit t a q v := by
   induction v with
   | nil => rfl
   | cons b v ih => cases b with
     | H => rfl
     | V => simpa only [trimL,hit,run,hz] using ih
 exact (left _).trans (trim_hit _ _ _ h _)
end CrimSix.Hook
