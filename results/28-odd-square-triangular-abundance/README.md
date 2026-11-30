# Abundant odd-indexed square-triangular numbers

The square-triangular number at odd index $51{,}975$ is abundant. It has $79{,}578$ decimal digits, but its abundance follows from a short list of certified prime-power divisors. We also prove that the abundancy ratios at odd indices are unbounded.

**Lean status:** The Pell identity exhibits a square-triangular value at every index; all 25 stated prime powers provably divide the recurrence term at index 51,975, and Lean checks the resulting strict arithmetic abundance inequality. The divisor-sum correspondence and the unboundedness argument are not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `python3 verify.py`
- `python3 agent_verify.py`
