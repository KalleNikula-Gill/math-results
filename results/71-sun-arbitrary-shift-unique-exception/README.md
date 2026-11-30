# Sun’s arbitrary-shift primitive circle conjecture: exact exception

The shift 2 in the field of 11 elements is the sole exception over finite fields of order greater than 7. The counterexample predates the positive classification presented here.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** Conjecture 3.8 in Sun’s [Some new problems in additive combinatorics](https://arxiv.org/pdf/1309.1679v9#page=11), dated September 17, 2013. The one negative case was [previously recorded](https://the-omega-institute.github.io/trureturing-mdbook/Problems/sun-2013-circular-primitive-permutation-refutation.html).

**Lean status:** Partial. Checks all shifts in the field of 11 elements and proves the anchored cycle obstruction at shift 2. The large-field argument and certificate coverage across other orders are not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 verify_q11.py` and `python3 verify_certificates.py` in [supplement](supplement/). The full witness file is `exact_field_cycles.log`. The verifier checks the field constructions, finite screen, and witness records.
