# Murthy’s decimal signature conjecture

Every positive n begins an n-digit decimal integer with the same multiset of prime-factor exponents.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** [OEIS A086558](https://oeis.org/A086558).

**Lean status:** Partial. Checks the eight exceptional witnesses and the cutoff applicability for the smaller covered inputs. Dusart’s short-interval theorem and the all-n construction are not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 verify_small.py` in [supplement](supplement/) for the exact exceptional rows.
