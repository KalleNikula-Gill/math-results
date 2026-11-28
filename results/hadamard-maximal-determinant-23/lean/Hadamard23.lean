import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Hadamard23

def witness : Matrix (Fin 23) (Fin 23) ℤ :=
  fun i j => ((#[
    #[-1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1],
    #[-1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1],
    #[1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1],
    #[-1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1],
    #[1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1],
    #[-1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1],
    #[1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1],
    #[-1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1],
    #[-1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1],
    #[-1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1],
    #[-1, -1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1],
    #[-1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1],
    #[-1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1],
    #[1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1],
    #[-1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1],
    #[1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1],
    #[-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1],
    #[-1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1],
    #[1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1],
    #[1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1],
    #[-1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1],
    #[-1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1],
    #[1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1]] : Array (Array ℤ))[i.val]!)[j.val]!

def leftCert : Matrix (Fin 23) (Fin 23) ℤ :=
  fun i j => ((#[
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-1, 1, 1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, -1, -1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-1, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-3, 0, -2, 0, 1, -1, 1, -1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-1, -1, -1, 1, -1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-5, -3, -5, 3, -3, 3, 0, 0, 1, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-2, 1, 0, -1, 0, 0, 0, 0, 0, 2, 1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[5, -1, 0, 7, -3, 0, 0, -3, 0, -5, -1, 1, -5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-3, 13, 3, 7, -5, -5, -5, -5, -3, 3, 3, -3, 3, 5, -3, 5, 0, 0, 0, 0, 0, 0, 0],
    #[-1, 3, -1, 3, 3, 3, -3, -3, -1, -1, -1, -1, -3, 3, -3, 3, 6, 0, 0, 0, 0, 0, 0],
    #[-4, 12, -4, 12, 21, 21, -12, -12, -7, -7, -1, -1, -18, 21, -18, 21, 33, 9, 0, 0, 0, 0, 0],
    #[-2, 15, -2, 15, 6, 6, -6, -6, -8, -8, -5, -5, -9, 15, -9, 15, 21, 0, 9, 0, 0, 0, 0],
    #[43, -3, 43, -3, -58, -58, 58, 58, -41, -41, 72, 72, 16, -3, 16, -3, -61, 71, 55, 71, 0, 0, 0],
    #[-239, -81, -239, -81, 170, 170, -170, -170, 181, 181, -240, -240, -128, -81, -128, -81, 257, -211, -251, -211, 168, 0, 0],
    #[-1159, -449, -1159, -449, 1274, 1274, -1274, -1274, 1061, 1061, -768, -768, -176, -449, -176, -449, 545, -1011, -1723, -1011, 304, 584, 0],
    #[-1283, 1055, -1283, 1055, 1055, 1055, -1055, -1055, 1732, 1732, 354, 354, 1158, 1055, 1158, 1055, -1530, -1082, -1723, -1082, -1217, 2423, 1723]] : Array (Array ℤ))[i.val]!)[j.val]!

def upperCert : Matrix (Fin 23) (Fin 23) ℤ :=
  fun i j => ((#[
    #[-1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1],
    #[0, -2, -2, 0, 0, 2, 0, 2, 2, -2, 0, 2, -2, 0, 0, 0, -2, 0, 0, 2, 0, -2, 0],
    #[0, 0, 2, -2, 2, -2, 2, -2, -2, 2, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, -4, 4, 0, 4, 0, -2, 2, 0, 0, 0, 0, 2, -2, -2, 2, 2, 2, 2, -2, -2],
    #[0, 0, 0, 0, 4, 0, 4, 0, -2, 2, -4, 4, -4, 4, 6, -2, 2, -2, 2, 2, -2, 2, -2],
    #[0, 0, 0, 0, 0, 4, 0, 4, 2, -2, 4, -4, 4, -4, -2, 6, 2, -2, 2, 2, -2, 2, -2],
    #[0, 0, 0, 0, 0, 0, -2, 0, -2, 2, 0, 0, 2, -2, 0, 2, 2, -2, -2, -2, 0, 0, 2],
    #[0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 0, 0, -2, 2, 2, 0, 2, -2, -2, -2, 0, 0, 2],
    #[0, 0, 0, 0, 0, 0, 0, 0, -4, 6, -6, 4, 2, 2, 0, 0, 0, 0, 0, -2, 2, 2, -2],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 10, -10, 0, 10, 10, 0, 0, 0, 0, 0, -10, 10, 10, -10],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -8, 8, -2, 0, 0, 0, 0, 2, -4, 2, 2, -4],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30, 30, 0, 0, 0, 0, 0, 10, -20, 10, 10, -20],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 10, -10, 2, 2, -2, -2, 2, 2, -6],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30, -34, 16, -14, 4, 14, 14, 4, -14, 6],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 10, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60, -30, 30, 30, 30, 30, -30, -30],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, -6, 38, 26, 14, 14, -10],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 230, 128, 56, 56, -46],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 142, 118, 82, -8, -14],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -336, -272, -822, 372],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1168, 3678, -708],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17230, -9332],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -28274]] : Array (Array ℤ))[i.val]!)[j.val]!

def rowPerm : Equiv.Perm (Fin 23) := Equiv.swap (1 : Fin 23) 2 * Equiv.swap (4 : Fin 23) 5 * Equiv.swap (13 : Fin 23) 14 * Equiv.swap (17 : Fin 23) 18

def permuted : Matrix (Fin 23) (Fin 23) ℤ := witness.submatrix rowPerm id

theorem witness_sign (i j : Fin 23) : witness i j = -1 ∨ witness i j = 1 := by
  exact (by decide +kernel : ∀ i j : Fin 23, witness i j = -1 ∨ witness i j = 1) i j

private theorem leftTriangular : leftCert.BlockTriangular OrderDual.toDual := by
  exact (by decide +kernel : ∀ i j : Fin 23, OrderDual.toDual j < OrderDual.toDual i → leftCert i j = 0)

private theorem upperTriangular : upperCert.BlockTriangular id := by
  exact (by decide +kernel : ∀ i j : Fin 23, j < i → upperCert i j = 0)

private def sumFin : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

private theorem sumFin_eq (n : ℕ) (f : Fin n → ℤ) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [Fin.sum_univ_succ]; exact congrArg (f 0 + ·) (ih _)

private def prodFin : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, f => f 0 * prodFin n (fun i => f i.succ)

private theorem prodFin_eq (n : ℕ) (f : Fin n → ℤ) :
    prodFin n f = ∏ i, f i := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih => rw [Fin.prod_univ_succ]; exact congrArg (f 0 * ·) (ih _)

private theorem multiplyCert : leftCert * permuted = upperCert := by
  ext i j
  rw [Matrix.mul_apply, ← sumFin_eq]
  exact (by decide +kernel : ∀ i j : Fin 23,
    sumFin 23 (fun k => leftCert i k * permuted k j) = upperCert i j) i j

private theorem left_det : leftCert.det = 1399952388925440 := by
  rw [Matrix.det_of_lowerTriangular leftCert leftTriangular, ← prodFin_eq]
  decide +kernel

private theorem upper_det : upperCert.det = 3891093881927554553610240000000 := by
  rw [Matrix.det_of_upperTriangular upperTriangular, ← prodFin_eq]
  decide +kernel

private theorem perm_sign : rowPerm.sign = 1 := by
  unfold rowPerm
  simp [map_mul]

private theorem determinantFromCertificate
    {ι : Type} [Fintype ι] [DecidableEq ι] {M L U : Matrix ι ι ℤ}
    (σ : Equiv.Perm ι) (dL dU dM : ℤ)
    (hσ : σ.sign = 1) (hmul : L * M.submatrix σ id = U)
    (hL : L.det = dL) (hU : U.det = dU) (hL0 : dL ≠ 0)
    (hd : dU = dL * dM) : M.det = dM := by
  have h := congrArg (fun A : Matrix ι ι ℤ => A.det) hmul
  change (L * M.submatrix σ id).det = U.det at h
  rw [Matrix.det_mul, Matrix.det_permute, hL, hU, hσ] at h
  have hh : dL * M.det = dU := by simpa using h
  exact mul_left_cancel₀ hL0 (hh.trans hd)

theorem witness_det : witness.det = (2 : ℤ)^22 * 662671875 :=
  determinantFromCertificate (M := witness) (L := leftCert) (U := upperCert)
    rowPerm 1399952388925440 3891093881927554553610240000000 _
    perm_sign multiplyCert left_det upper_det (by decide +kernel) (by decide +kernel)

theorem witness_det_normalized : witness.det / (2 : ℤ)^22 = 662671875 :=
  (congrArg (fun x : ℤ => x / (2 : ℤ)^22) witness_det).trans (by decide +kernel)

theorem exists_sign_witness :
    ∃ M : Matrix (Fin 23) (Fin 23) ℤ,
      (∀ i j, M i j = -1 ∨ M i j = 1) ∧ M.det / (2 : ℤ)^22 = 662671875 :=
  ⟨witness, witness_sign, witness_det_normalized⟩

end Hadamard23

#print axioms Hadamard23.witness_sign
#print axioms Hadamard23.witness_det
#print axioms Hadamard23.witness_det_normalized
#print axioms Hadamard23.exists_sign_witness
