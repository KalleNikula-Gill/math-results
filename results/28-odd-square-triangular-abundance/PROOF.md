# An abundant odd-indexed square-triangular number

Ivan N. Ianakiev [conjectured in OEIS A001110, 30 September 2014](https://oeis.org/A001110) that every odd-indexed square-triangular number is deficient. This is false. The term \(A_{51975}\) is a 79,578-digit counterexample, and in fact the abundancy ratios on odd indices are unbounded.

## Explicit witness

Write \(A_n=U_n^2\), where \(U_0=0,\ U_1=1,\ U_{n+2}=6U_{n+1}-U_n\). These initial values and recurrence are those of [A001109](https://oeis.org/A001109), the square roots of A001110. For an independent check, expand \((3+2\sqrt2)^n=V_n+2U_n\sqrt2\); the norm identity \(V_n^2-8U_n^2=1\) gives \(U_n^2=j(j+1)/2\) for \(j=(V_n-1)/2\).

For \(n=51975\), the following pairs \((p,e)\) give certified divisors \(p^e\mid U_n\):

\[
\begin{aligned}
&(5,3),(7,2),(13,2),(23,1),(29,1),(31,2),(41,1),(53,1),(71,1),\\
&(109,1),(127,1),(149,1),(151,1),(197,1),(199,1),(239,1),(269,1),\\
&(271,1),(349,1),(353,1),(461,1),(463,1),(631,1),(751,1),(991,1).
\end{aligned}
\]

All 25 bases are distinct primes. A compact verification is to compute the lower-left entry of
\[
\begin{pmatrix}6&-1\\1&0\end{pmatrix}^{51975}
\]
modulo each \(p^e\) by repeated squaring; it is zero in all 25 cases. With \(D=\prod p^{2e}\), these checks prove \(D\mid A_{51975}\). The exact comparison
\[
 \prod_{(p,e)} (1+p+\cdots+p^{2e})>2\prod_{(p,e)}p^{2e}
\]
holds by integer multiplication, giving \(\sigma(D)/D>2.00086\). Since \(\sigma(M)/M=\sum_{d\mid M}1/d\) is monotone under divisibility, \(\sigma(A_{51975})/A_{51975}\ge\sigma(D)/D>2\). No factorization of the entire 79,578-digit integer is needed. The [raw integer](COUNTEREXAMPLE.txt), [exact script](verify.py) and [certificate transcript](verify.log) are included.

A 2016 note on the same OEIS page relies on odd-index terms having at most two distinct prime factors, which is not true. Already \(U_{15}\) is divisible by \(U_3=35\) and \(U_5=1189=29\cdot41\), as can also be checked directly by the same recurrence. No minimality claim is made for \(n=51975\).

## Stronger conclusion

The [independent structural proof](SECOND-DERIVATION.md) shows that \(\sigma(A_n)/A_n\) is unbounded even over odd \(n\). It also gives a second explicit witness using only 15 prime divisors of a different odd-indexed term.
