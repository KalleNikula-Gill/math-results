# Bermond–Thomassen conjecture: four disjoint cycles

**Partial result.** If a smallest counterexample to four disjoint directed cycles at minimum outdegree seven exists, its order is between 18 and 87 inclusive. The general case is unresolved.

**Lean status:** Partial formalization: Lean checks the feedback-prefix lower bound, the omitted-predecessor incidence injection, and the conditional finite cap and family calculations. The reductions from a digraph and the complete interval bound are not formalized. Some finite checks use native evaluation. [Lean source and replay](lean/). AI-assisted working proof; not externally refereed.

See [proof and reproduction instructions](joint_blockers_proof.txt). Integer checks are in [the verifier](verify_joint_blockers.py); it can emit four standard SMT-LIB instances or replay them with libz3. The reduction uses the known three-cycle theorem and McCuaig’s feedback vertex theorem.
