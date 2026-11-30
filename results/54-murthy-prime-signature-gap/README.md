# Large gaps in Murthy's prime-signature sequence

Disproof: exact gaps 11, 53 and 103.

- [Manuscript](paper/paper.pdf) ([LaTeX](paper/paper.tex))
- [Reproduction files](supplement/)
- [Lean project](lean/)

## Scope

The gap-11 disproof is fully checked in Mathlib, including greedy reachability and proof that no earlier successor is eligible. The gap-53 and gap-103 examples have exact Python certificates but are not formalized.

## Reproduce

From the supplement directory, run `python3 verify_small.py; python3 huge_certificate.py`. This AI-assisted manuscript has not been externally refereed.
