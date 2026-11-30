# A compressed witness at \(N=10^{100}\)

The three square tests for the construction in the proof are
\(H_D=4\lfloor N/D\rfloor+1\), for \(D=3,6,12\).
The exact integer square roots and positive remainders are:

| \(D\) | \(\lfloor\sqrt{H_D}\rfloor\) | \(H_D-\lfloor\sqrt{H_D}\rfloor^2\) |
|---|---|---|
| 3 | 115470053837925152901829756100391491129520350254025 | 86649587604635280962627070215200858019451304632708 |
| 6 | 81649658092772603273242802490196379732198249355222 | 55132204424251750058818326572025538812727927997381 |
| 12 | 57735026918962576450914878050195745564760175127012 | 79397423820121396691571645603995960069623001285189 |

In particular the first test already succeeds, so use \(D=3\).
The seed is
\[
 (2,1,3,21,8,9,5,12,15,11,18,20,7,6,4).
\]
For each listed marked edge, replace its orientation from \(a\)
to \(b\) by \((a,B,B-a,B-2a,\ldots,b)\); if the seed has
the reverse orientation, use the reverse replacement.

| Anchor \(a\) | Residue \(r\) | Frontier \(b\) | Last label \(B\) | \(B/a\) | Inserted labels \((B-b)/a\) |
|---|---|---|---|---|---|
| 3 | 0 | 21 | \(N-1\) | \((N-1)/3\) | \((N-22)/3\) |
| 6 | 1 | 7 | \(N-3\) | \((N-3)/6\) | \((N-10)/6\) |
| 6 | 4 | 4 | \(N\) | \(N/6\) | \((N-4)/6\) |
| 18 | 2 | 20 | \(N-8\) | \((N-8)/18\) | \((N-28)/18\) |
| 18 | 11 | 11 | \(N-17\) | \((N-17)/18\) | \((N-28)/18\) |
| 9 | 5 | 5 | \(N-5\) | \((N-5)/9\) | \((N-10)/9\) |
| 9 | 8 | 8 | \(N-2\) | \((N-2)/9\) | \((N-10)/9\) |

The seed contributes 15 vertices, and the seven inserted-label
counts sum to \(N-15\). The resulting path has exactly \(N\)
vertices and begins
\[
 (2,1,3,N-1,N-4,N-7,\ldots).
\]
Its reciprocal sum is exactly one. The program
[verify_giant.py](verify_giant.py) replays the integer square
tests, progression disjointness and length, exact telescoped
reciprocal sum, and all product-distinctness checks without
expanding a progression or materializing the large path.
