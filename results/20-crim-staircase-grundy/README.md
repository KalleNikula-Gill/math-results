# Grundy values of staircases in CRIM

The staircase of size $n$ has normal-play Grundy value $0$ for even $n$, $1$ for $n=1,3,5$, and $2$ for all other odd $n$. Symbolic checks on boundary block types combine with induction on word length.

**Lean status:** Exact ordinary-staircase Grundy values for indices 1–9, computed from raw partition moves. The symbolic abstraction, all-perimeter induction, and boundary-word correspondence are not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `g++ -O3 -std=c++20 low_five_abstraction.cpp -o /tmp/low_five_abstraction && /tmp/low_five_abstraction`
- `g++ -O3 -std=c++20 even_one_exclusion.cpp -o /tmp/even_one_exclusion && /tmp/even_one_exclusion`
- `g++ -O3 -std=c++20 odd_two_exclusion.cpp -o /tmp/odd_two_exclusion && /tmp/odd_two_exclusion`
- `g++ -O3 -std=c++20 independent_raw_review.cpp -o /tmp/independent_raw_review && /tmp/independent_raw_review`
