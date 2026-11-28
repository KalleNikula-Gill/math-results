import Generic
namespace CrimSix.Hook
open Letter
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev K := Fin 111
private def jumpH : Array K := #[1, 1, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 8, 32, 34, 36, 38, 40, 42, 44, 12, 14, 46, 48, 50, 52, 54, 56, 57, 58, 60, 62, 64, 66, 57, 64, 64, 64, 64, 42, 64, 73, 75, 77, 79, 81, 28, 79, 79, 79, 79, 54, 79, 38, 85, 87, 60, 62, 64, 40, 64, 62, 62, 62, 85, 64, 64, 42, 42, 96, 98, 75, 77, 79, 52, 79, 77, 77, 77, 96, 54, 64, 85, 64, 62, 85, 64, 64, 64, 62, 64, 64, 79, 96, 79, 77, 96, 77, 79, 64, 85, 85, 85, 62, 96, 96, 64]
private def jumpV : Array K := #[2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 9, 33, 35, 37, 39, 41, 43, 11, 13, 45, 47, 49, 51, 53, 55, 15, 21, 59, 61, 63, 65, 19, 67, 68, 69, 21, 70, 71, 72, 74, 76, 78, 80, 27, 82, 83, 52, 29, 54, 30, 84, 39, 86, 33, 88, 89, 90, 35, 91, 92, 93, 94, 39, 69, 70, 43, 95, 97, 45, 99, 100, 77, 47, 79, 48, 101, 102, 51, 56, 103, 104, 105, 106, 61, 90, 91, 65, 107, 67, 72, 96, 73, 108, 109, 76, 81, 82, 103, 86, 110, 88, 93, 98, 99, 105]
def jump (s : K) (b : Letter) : K := (match b with | H => jumpH | V => jumpV)[s.val]!
abbrev track := scan' jump 0
private def tBadH : Array (Fin 5) := #[1, 2, 2, 3, 4]
private def tBadV : Array (Fin 5) := #[0, 1, 3, 4, 4]
def tBad (s : (Fin 5)) (b : Letter) : (Fin 5) := (match b with | H => tBadH | V => tBadV)[s.val]!
private def acBad : Array Bool := #[false, false, false, false, true]
def aBad (q : (Fin 5)) := acBad[q.val]!
private def gABad : Array Nat := #[16, 16, 24, 24, 24, 28, 24, 28, 24, 28, 30, 28, 24, 28, 30, 28, 24, 28, 30, 28, 31, 30, 30, 28, 24, 28, 30, 28, 31, 30, 30, 28, 30, 28, 31, 30, 30, 28, 31, 31, 31, 30, 31, 30, 30, 28, 31, 30, 30, 28, 31, 31, 31, 30, 31, 30, 30, 31, 30, 28, 31, 31, 31, 30, 31, 30, 30, 31, 31, 31, 31, 30, 30, 30, 28, 31, 31, 31, 30, 31, 30, 30, 31, 31, 30, 31, 30, 30, 31, 31, 31, 31, 30, 30, 31, 30, 31, 30, 30, 31, 31, 30, 31, 31, 30, 30, 31, 30, 30, 31, 30]
def gBad (s : K) := gABad[s.val]!
private def dABad : Array Nat := #[0, 16, 16, 24, 24, 24, 24, 28, 24, 28, 28, 28, 24, 28, 30, 28, 24, 28, 30, 28, 30, 30, 30, 28, 24, 28, 30, 28, 31, 30, 30, 28, 30, 28, 31, 30, 30, 28, 31, 31, 31, 30, 31, 30, 30, 28, 31, 30, 30, 28, 31, 31, 31, 30, 31, 30, 30, 31, 30, 28, 31, 31, 31, 30, 31, 30, 30, 31, 31, 31, 31, 30, 30, 30, 28, 31, 31, 31, 30, 31, 30, 30, 31, 31, 30, 31, 30, 30, 31, 31, 31, 31, 30, 30, 31, 30, 31, 30, 30, 31, 31, 30, 31, 31, 30, 30, 31, 30, 30, 31, 30]
def dBad (s : K) := dABad[s.val]!
abbrev Bad (w : Word) := hit tBad aBad 0 w
theorem eqBad (w : Word) :
 (bits (gBad (track w)) (0 : (Fin 5)) = Bad w) ∧
 (bits (dBad (track w)) (0 : (Fin 5)) = true ↔ ∃ v, Delete w v ∧ Bad v = true) := by
 apply verify
 · decide +kernel
 · decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
theorem normBad (w : Word) : Bad (norm w) = Bad w := norm_hit _ _ _ (by decide +kernel) rfl _

private def tOneH : Array (Fin 8) := #[1, 2, 2, 5, 4, 7, 4, 5]
private def tOneV : Array (Fin 8) := #[0, 3, 4, 6, 4, 2, 3, 4]
def tOne (s : (Fin 8)) (b : Letter) : (Fin 8) := (match b with | H => tOneH | V => tOneV)[s.val]!
private def acOne : Array Bool := #[true, true, true, false, false, false, false, false]
def aOne (q : (Fin 8)) := acOne[q.val]!
private def gAOne : Array Nat := #[7, 7, 33, 33, 136, 1, 136, 1, 32, 66, 0, 1, 32, 66, 0, 1, 136, 0, 1, 8, 0, 0, 0, 1, 136, 0, 1, 8, 0, 0, 0, 1, 0, 0, 0, 1, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0]
def gOne (s : K) := gAOne[s.val]!
private def dAOne : Array Nat := #[0, 7, 7, 39, 39, 33, 175, 33, 143, 169, 137, 1, 175, 235, 137, 1, 39, 99, 234, 67, 32, 67, 1, 1, 175, 99, 235, 75, 32, 67, 1, 1, 137, 9, 169, 75, 9, 9, 136, 0, 1, 9, 0, 1, 1, 9, 169, 75, 9, 75, 136, 0, 1, 9, 0, 1, 1, 32, 0, 67, 168, 67, 1, 75, 0, 67, 66, 66, 0, 1, 0, 1, 1, 0, 67, 168, 67, 1, 75, 0, 67, 67, 66, 0, 1, 0, 0, 1, 66, 9, 1, 0, 9, 9, 8, 1, 0, 0, 1, 66, 9, 9, 8, 0, 0, 1, 8, 67, 1, 8, 1]
def dOne (s : K) := dAOne[s.val]!
abbrev One (w : Word) := hit tOne aOne 0 w
theorem eqOne (w : Word) :
 (bits (gOne (track w)) (0 : (Fin 8)) = One w) ∧
 (bits (dOne (track w)) (0 : (Fin 8)) = true ↔ ∃ v, Delete w v ∧ One v = true) := by
 apply verify
 · decide +kernel
 · decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
theorem normOne (w : Word) : One (norm w) = One w := norm_hit _ _ _ (by decide +kernel) rfl _

private def tZeroH : Array (Fin 7) := #[1, 2, 4, 6, 2, 5, 6]
private def tZeroV : Array (Fin 7) := #[0, 3, 5, 1, 6, 5, 5]
def tZero (s : (Fin 7)) (b : Letter) : (Fin 7) := (match b with | H => tZeroH | V => tZeroV)[s.val]!
private def acZero : Array Bool := #[false, false, false, true, false, false, true]
def aZero (q : (Fin 7)) := acZero[q.val]!
private def gAZero : Array Nat := #[72, 72, 18, 18, 5, 8, 5, 8, 18, 1, 0, 2, 18, 1, 0, 2, 5, 8, 0, 1, 0, 0, 1, 8, 5, 8, 0, 1, 0, 0, 1, 8, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
def gZero (s : K) := gAZero[s.val]!
private def dAZero : Array Nat := #[0, 72, 72, 90, 90, 18, 95, 26, 77, 31, 13, 8, 95, 31, 13, 10, 90, 19, 23, 11, 18, 3, 2, 2, 95, 27, 23, 11, 18, 3, 3, 10, 13, 9, 23, 9, 1, 11, 5, 8, 1, 9, 1, 9, 9, 11, 23, 9, 1, 11, 5, 8, 1, 9, 1, 9, 9, 18, 2, 3, 23, 9, 0, 3, 0, 1, 1, 1, 2, 1, 1, 3, 3, 3, 11, 23, 9, 0, 3, 0, 1, 1, 1, 2, 3, 1, 9, 9, 9, 3, 0, 0, 1, 1, 1, 9, 1, 9, 9, 9, 3, 1, 1, 1, 3, 3, 3, 1, 3, 3, 9]
def dZero (s : K) := dAZero[s.val]!
abbrev Zero (w : Word) := hit tZero aZero 0 w
theorem eqZero (w : Word) :
 (bits (gZero (track w)) (0 : (Fin 7)) = Zero w) ∧
 (bits (dZero (track w)) (0 : (Fin 7)) = true ↔ ∃ v, Delete w v ∧ Zero v = true) := by
 apply verify
 · decide +kernel
 · decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
theorem normZero (w : Word) : Zero (norm w) = Zero w := norm_hit _ _ _ (by decide +kernel) rfl _

private def tNormalH : Array (Fin 8) := #[1, 2, 2, 5, 4, 7, 7, 5]
private def tNormalV : Array (Fin 8) := #[0, 3, 4, 6, 4, 2, 3, 4]
def tNormal (s : (Fin 8)) (b : Letter) : (Fin 8) := (match b with | H => tNormalH | V => tNormalV)[s.val]!
private def acNormal : Array Bool := #[true, true, true, false, false, false, false, false]
def aNormal (q : (Fin 8)) := acNormal[q.val]!
private def gANormal : Array Nat := #[7, 7, 33, 33, 136, 1, 136, 1, 96, 66, 0, 1, 96, 66, 0, 1, 136, 8, 1, 8, 0, 0, 0, 1, 136, 8, 1, 8, 0, 0, 0, 1, 0, 66, 0, 1, 0, 66, 0, 0, 0, 0, 0, 0, 0, 66, 0, 1, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]
def gNormal (s : K) := gANormal[s.val]!
private def dANormal : Array Nat := #[0, 7, 7, 39, 39, 33, 175, 33, 143, 169, 137, 1, 239, 235, 137, 1, 103, 99, 234, 67, 96, 67, 1, 1, 239, 107, 235, 75, 96, 67, 1, 1, 137, 9, 233, 75, 9, 9, 136, 8, 1, 9, 0, 1, 1, 75, 233, 75, 9, 75, 136, 8, 1, 9, 0, 1, 1, 96, 66, 67, 232, 75, 1, 75, 0, 67, 66, 66, 66, 1, 0, 1, 1, 67, 75, 232, 75, 1, 75, 0, 67, 67, 66, 66, 1, 1, 9, 9, 74, 75, 1, 0, 9, 9, 8, 1, 1, 9, 9, 74, 75, 9, 8, 1, 67, 67, 74, 67, 67, 74, 9]
def dNormal (s : K) := dANormal[s.val]!
abbrev Normal (w : Word) := hit tNormal aNormal 0 w
theorem eqNormal (w : Word) :
 (bits (gNormal (track w)) (0 : (Fin 8)) = Normal w) ∧
 (bits (dNormal (track w)) (0 : (Fin 8)) = true ↔ ∃ v, Delete w v ∧ Normal v = true) := by
 apply verify
 · decide +kernel
 · decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
 · intro s b; cases b <;> revert s <;> decide +kernel
theorem normNormal (w : Word) : Normal (norm w) = Normal w := norm_hit _ _ _ (by decide +kernel) rfl _

private def fmtA : Array Nat := #[0, 3, 1, 3, 2, 1, 3, 3, 2, 1, 2, 1, 3, 3, 3, 3, 2, 1, 2, 1, 2, 1, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 1]
def fmtH (s : K) := fmtA[s.val]!
theorem trackedFmt (w : Word) : fmtH (track w) = form w := by
 have ht (s : K) (b : Letter) : fmtH (jump s b) = formStep (fmtH s) b := by
   cases b <;> revert s <;> decide +kernel
 induction w with
 | nil => rfl
 | cons b w ih => exact (ht _ _).trans (congrArg (fun n => formStep n b) ih)

theorem localCert (s : K) : (fmtH s = 0 ∨ fmtH s = 2) → bits (gBad s) (0 : Fin 5) = false →
 bits (dBad s) (0 : Fin 5) = false ∧
 (bits (gOne s) (0 : Fin 8) = true ↔ (fmtH s = 0 ∨ bits (dZero s) (0 : Fin 7) = true) ∧ ¬bits (dOne s) (0 : Fin 8) = true) ∧
 (bits (gZero s) (0 : Fin 7) = true ↔ fmtH s = 2 ∧ ¬bits (dZero s) (0 : Fin 7) = true) ∧
 (bits (gNormal s) (0 : Fin 8) = true ↔ ¬bits (dNormal s) (0 : Fin 8) = true) := by
 revert s; decide +kernel
end CrimSix.Hook
