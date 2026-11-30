# Structural proof: unbounded abundancy at odd indices

Let \(\chi_2(p)=(2/p)\) for an odd prime \(p\). Work in \(R_p=\mathbb{F}_p[z]/(z^2-2)\), with \(\alpha=3+2z\) and \(\alpha^{-1}=3-2z\). The Frobenius formula \(z^p=\chi_2(p)z\) gives \(\alpha^p=\alpha^{\chi_2(p)}\), hence \(\alpha^{p-\chi_2(p)}=1\). For \(p\equiv5,7\pmod8\), the integer \(r_p=(p-\chi_2(p))/2\) is odd. If \(r_p\mid n\), then \(\alpha^n=\alpha^{-n}\). Since \(\alpha^n-\alpha^{-n}=4U_n z\) and \(4z\) is a unit, \(p\mid U_n\).

Given any finite set \(\mathcal P\) of these primes, take the odd integer \(n=\operatorname{lcm}(r_p:p\in\mathcal P)\). Then \(\prod_{p\in\mathcal P}p^2\mid A_n\), so
\[
 \frac{\sigma(A_n)}{A_n}\ge\prod_{p\in\mathcal P}\left(1+\frac1p+\frac1{p^2}\right).
\]
The reciprocal sum of primes \(p\equiv5,7\pmod8\) diverges, for example by the standard prime reciprocal theorem in residue classes. For a short derivation, the real character \(\chi_{-8}\) is \(+1\) at 1 and 3 and \(-1\) at 5 and 7 modulo 8. The block contributions to \(L(1,\chi_{-8})\) are strictly positive. The series converges by bounded partial sums, so the value is finite and positive and \(L(s,\chi_{-8})\) tends to it as \(s\downarrow1\). For \(s>1\), expanding the Euler products gives \(\log L(s,\chi_{-8})=\sum_p\chi_{-8}(p)p^{-s}+O(1)\) and \(\log\zeta(s)=\sum_p p^{-s}+O(1)\), with bounded remainder as \(s\downarrow1\). Subtracting yields the stated divergence over the two negative-character classes. Thus the displayed products are unbounded.

For a particularly simple finite instance, take
\[
\mathcal P=\{5,7,13,23,29,31,37,47,53,61,71,79,101,103,109\}.
\]
The least common multiple of their explicit allowed odd divisors \(r_p\) is \(31{,}121{,}455{,}365\), and the abundance lower bound is exactly
\[
\frac{81493382986689281771639102186492541}{40533726339768646040177662914195325}>2.
\]
This is a second complete certificate with no need to expand its much larger square-triangular number.
