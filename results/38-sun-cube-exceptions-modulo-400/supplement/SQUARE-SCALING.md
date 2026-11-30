# Elementary companion: the A301640 limit inferior

The [original entry](https://oeis.org/A301640) defines a(n) to be the
largest e≥0 such that $n^2-3\cdot2^e$ is a norm $x^2+2y^2$, and −1 if
there is no such e. It conjectures, separately, a positive pointwise
lower bound and that $\liminf a(n)/\log n=0$. The pointwise lower bound
is already refuted by [Sun's published seed](https://oeis.org/A301471)
m=5884015571. The limit inferior also follows from the infinitely many
prime-square counterexamples in result #36. Here is an independent
elementary proof with an explicit infinite sequence.

For an odd integer m and j≥1 let n=$2^j m$. If e≥2j, division by
$4^j$ gives the old norm question at m with exponent e−2j: a norm
divisible by 4 has both coordinates even. If e<2j, write r=2j−e
and divide the residual by $2^e$. Dividing an even norm by 2
preserves its norm form, since x is even and
$(x^2+2y^2)/2=y^2+2(x/2)^2$. The resulting odd number $2^r m^2-3$
is 7 modulo 8 for r=1, and 5 modulo 8 for r≥3; odd norms are
1 or 3 modulo 8. The only remaining case is r=2. For Sun's seed,
$4m^2-3=138486556959081824161$ has exact valuation 1 at the prime
2749, which is 5 modulo 8. At a prime p that is 5 or 7 modulo 8,
$-2$ is not a square modulo p, so the valuation of any nonzero
norm is even by repeated descent.

The accompanying `square_scaling.py` replays the published seed's
64 possible exponents by exact proper-square checks, and the 2749
certificate for the new case. Thus $a(2^j m)=-1$ for every j≥0.
Since a(n)≥−1, the infinite sequence proves the claimed limit
inferior is 0. No new prime-square numerical example is claimed.
