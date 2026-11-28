# Exact clearing on every odd cycle

**Lean status:** Partial formalization: Lean verifies the pure-pile obstruction and the all-size lower bound. The matching upper bound and finite upper certificates are not formalized. [Lean source and replay](lean/). **Review status:** AI-assisted manuscript; not externally refereed.

Read PROOF.md. The bound concerns ending with exactly one pebble, not just a pile.
Reproduce offline on Linux with Python 3 + NumPy, libz3.so.4, and g++:
    python3 replay.py
Set CLEAR_JOBS to change the number of simultaneous finite cases (default 2).
Inputs are fully regenerated; no logs or precomputed data are trusted. All decisions are exact, except floating-point priority used only to choose the order of exhaustive splits/sort. No network access is used.
TRANSFER.md gives a self-contained derivation of the signed flow and interval comparison used in PROOF.md. The lemmas/ directory also preserves the original detailed intermediate notes; their dated statements about other problems or intermediate finite gaps do not qualify the final theorem.

The independent adjacency check in [review/check_adjacent_exact.py](review/check_adjacent_exact.py) covers the 48 cap, charge, and residue cases with integer arithmetic and Python's standard library, without Z3. Run it via `python3 review/check_adjacent_exact.py` from this folder.
