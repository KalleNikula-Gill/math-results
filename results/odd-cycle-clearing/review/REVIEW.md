# Independent replay of the adjacent-purse arithmetic

```sh
python3 check_adjacent_exact.py
```

This Python-standard-library check is separate from the archived Z3 run and does not use Lean. It checks every candidate cap kit by directly enumerating legal moves on the three-site path. For each cap, charge and scale residue, it then rules out affine intervals in the two purse-price coordinates. The check uses exact rational comparisons and residues modulo three, with a finite initial range and affine sign comparisons on each eventual scale class.
