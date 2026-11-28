"""Generate integer left-elimination certificate for the explicit order-23 witness."""
from fractions import Fraction as F
from pathlib import Path
from math import lcm, prod
import argparse, ast

p = argparse.ArgumentParser()
p.add_argument("witness_source", type=Path)
p.add_argument("output", type=Path)
args = p.parse_args()
w = {
    assignment.targets[0].id: ast.literal_eval(assignment.value)
    for assignment in ast.parse(args.witness_source.read_text()).body
    if isinstance(assignment, ast.Assign)
    and len(assignment.targets) == 1
    and isinstance(assignment.targets[0], ast.Name)
    and assignment.targets[0].id in {"ROWS", "EXPECTED"}
}
M = [[1 if c == '+' else -1 for c in row] for row in w["ROWS"]]
n = len(M)
assert n == 23 and all(len(row) == n for row in M)
A = [list(map(F, row)) for row in M]
swaps = []
for i in range(n):
    k = next(j for j in range(i,n) if A[j][i])
    if k != i:
        A[i], A[k] = A[k], A[i]
        swaps.append((i,k))
    for j in range(i+1,n):
        d = A[j][i]/A[i][i]
        for k in range(i,n):
            A[j][k] -= d*A[i][k]
P = [*range(n)]
for i,k in swaps:
    P[i], P[k] = P[k], P[i]
A = [list(map(F,M[i])) for i in P]
E = [[F(i==j) for j in range(n)] for i in range(n)]
for i in range(n):
    for j in range(i+1,n):
        d = A[j][i]/A[i][i]
        for k in range(n):
            A[j][k] -= d*A[i][k]
            E[j][k] -= d*E[i][k]
for i in range(n):
    d=lcm(*(x.denominator for x in (*A[i],*E[i])))
    E[i]=[int(d*x) for x in E[i]]
    A[i]=[int(d*x) for x in A[i]]
assert all(sum(E[i][k]*M[P[k]][j] for k in range(n)) == A[i][j] for i in range(n) for j in range(n))
assert prod(A[i][i] for i in range(n)) == prod(E[i][i] for i in range(n))*((-1)**len(swaps))*(w["EXPECTED"]<<22)
def arr(x):
    if isinstance(x,int): return str(x)
    return '#['+', '.join(map(arr,x))+']'
def mat(name,x):
    return f'def {name} : Matrix (Fin 23) (Fin 23) ℤ :=\n  fun i j => ((#[\n'+',\n'.join('    '+arr(row) for row in x)+f'] : Array (Array ℤ))[i.val]!)[j.val]!\n\n'
perm = ' * '.join(f'Equiv.swap ({i} : Fin 23) {j}' for i,j in swaps)
cert = '''import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Hadamard23

'''
cert += mat("witness", M)+mat("leftCert",E)+mat("upperCert",A)
cert += f'''def rowPerm : Equiv.Perm (Fin 23) := {perm}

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

private theorem left_det : leftCert.det = {prod(E[i][i] for i in range(n))} := by
  rw [Matrix.det_of_lowerTriangular leftCert leftTriangular, ← prodFin_eq]
  decide +kernel

private theorem upper_det : upperCert.det = {prod(A[i][i] for i in range(n))} := by
  rw [Matrix.det_of_upperTriangular upperTriangular, ← prodFin_eq]
  decide +kernel

private theorem perm_sign : rowPerm.sign = {(-1)**len(swaps)} := by
  unfold rowPerm
  simp [map_mul]

private theorem determinantFromCertificate
    {{ι : Type}} [Fintype ι] [DecidableEq ι] {{M L U : Matrix ι ι ℤ}}
    (σ : Equiv.Perm ι) (dL dU dM : ℤ)
    (hσ : σ.sign = 1) (hmul : L * M.submatrix σ id = U)
    (hL : L.det = dL) (hU : U.det = dU) (hL0 : dL ≠ 0)
    (hd : dU = dL * dM) : M.det = dM := by
  have h := congrArg (fun A : Matrix ι ι ℤ => A.det) hmul
  change (L * M.submatrix σ id).det = U.det at h
  rw [Matrix.det_mul, Matrix.det_permute, hL, hU, hσ] at h
  have hh : dL * M.det = dU := by simpa using h
  exact mul_left_cancel₀ hL0 (hh.trans hd)

theorem witness_det : witness.det = (2 : ℤ)^22 * {w["EXPECTED"]} :=
  determinantFromCertificate (M := witness) (L := leftCert) (U := upperCert)
    rowPerm {prod(E[i][i] for i in range(n))} {prod(A[i][i] for i in range(n))} _
    perm_sign multiplyCert left_det upper_det (by decide +kernel) (by decide +kernel)

theorem witness_det_normalized : witness.det / (2 : ℤ)^22 = {w["EXPECTED"]} :=
  (congrArg (fun x : ℤ => x / (2 : ℤ)^22) witness_det).trans (by decide +kernel)

theorem exists_sign_witness :
    ∃ M : Matrix (Fin 23) (Fin 23) ℤ,
      (∀ i j, M i j = -1 ∨ M i j = 1) ∧ M.det / (2 : ℤ)^22 = {w["EXPECTED"]} :=
  ⟨witness, witness_sign, witness_det_normalized⟩

end Hadamard23

#print axioms Hadamard23.witness_sign
#print axioms Hadamard23.witness_det
#print axioms Hadamard23.witness_det_normalized
#print axioms Hadamard23.exists_sign_witness
'''
args.output.write_text(cert)
