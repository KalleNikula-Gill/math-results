# Sun's arbitrary-shift conjecture: the counterexample in F_11

The conjecture asks, for every finite field \(\mathbb F_q\) with q>7
and every shift \(a_0\in\mathbb F_q\), for a cyclic ordering of all
nonzero elements such that \(a_0+a_i a_{i+1}\) is a primitive
root at every neighboring pair. It is false for \(q=11,a_0=2\).
This counterexample was already known; the new full corrected
classification is in PROOF.md.

The number 2 has order 10 modulo 11: \(2^5\equiv-1\) and
\(2^2\not\equiv1\). The primitive roots are the powers with
exponents \(1,3,7,9\), namely \(2,8,7,6\). Subtracting the
shift 2 and excluding zero, the only allowable neighboring
products are \(4,5,6\).

For the vertex 2, multiplication by 2 gives these products
at \(b=2,8,3\), respectively. Since a vertex cannot be adjacent
to itself in a cyclic permutation of ten distinct elements,
the only allowable neighbors of 2 are 3 and 8.
For the vertex 9, the same calculation gives \(b=9,3,8\),
respectively; its only allowable neighbors are also 3 and 8.

Both vertices must use both of their available edges in a
hypothetical spanning cycle. Consequently this cycle must
contain all four edges of \(2-3-9-8-2\). This is already a
complete cycle on four vertices, so it cannot be part of
one cycle on all ten vertices. Contradiction.

Independent replay:
    python verify_q11.py

Known prior reference: [Omega Institute, Sun 2013 Circular Primitive Permutation Refutation](https://the-omega-institute.github.io/trureturing-mdbook/Problems/sun-2013-circular-primitive-permutation-refutation.html).
The result here does not claim priority for the counterexample.
