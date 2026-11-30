# Three exact finite fixtures

These examples illustrate the main all-seed theorem. They are not
what disproves the asymptotic bound; that disproof uses the theorem
on arbitrarily large normalized prime gaps.

## A 101-digit exact term, more than four logarithms away

The primes
\[
 p=10^{100}+371467,\qquad q=10^{100}+373353
\]
are consecutive, with \(q-p=1886\). Their primality certificates
are stored in **prime_371467.json** and **prime_373353.json**.
Every one of the 1,885 interior integers is certified composite
by a proper small divisor or a strong base-2 witness.

For seed 2, the nearest-prime rule at the midpoint of \(p,q\)
chooses the lower prime. Therefore
\[
 \boxed{a_2(2\cdot10^{100}+744818)=10^{100}+371467.}
\]
At this exact index \(n\), the difference \(a_2(n)-n/2=-942\)
is less than \(-4\log n\). For instance \(n<3\cdot10^{100}\),
\(\log3<2\), and \(\log10<7/3\) by a finite positive Taylor sum
for \(e^{7/3}\). Hence \(4\log n<4(2+700/3)<942\).

## A 953-digit explicit index in a prime-free interval

The file **scaled_9200.json** gives 336 pairs \((p,r_p)\) with
distinct primes \(p\), covering every \(j=0,\ldots,9199\) with
some congruence \(j\equiv r_p\pmod p\).
Let \(R=\prod p\), and let \(A\) be the unique integer in
\([R,2R)\) such that \(A\equiv-r_p\bmod p\) for every pair.
Then \(A,\ldots,A+9199\) are all composite, by the listed proper
prime divisors. At the 953-digit index
\(n=2(A+4599)-2\), the nearest prime to \(A+4599\) lies at
distance at least 4600. Therefore
\[
 |a_2(n)-n/2|\ \ge4599\ > 2\log n.
\]
The index starts **67340156352952616282** and ends
**65759736082583503496**. Its decimal SHA-256, without a newline,
is **ca01a41dac3c2793bda3aee347aa25a034637140d37e6d85239e275b8744ad19**.

## Effective entry for a composite seed

For \(m=12000\), the exact prime switches to residue one are
\[
\begin{array}{r|r|r|r}
 \text{sum index}&\text{old prime}&\text{new prime}&\text{residue}\\ \hline
 2&5&7&343\\
 3&7&13&132\\
 4&13&37&25\\
 5&37&163&2\\
 98&163&167&1
\end{array}
\]
The primes 163 and 167 are consecutive. Thus the index shift is
\(C=98-163-167=-232\), and for \(n>98\) the term is the nearest
prime to \((n+232)/2\), with ties downward.

Run **python3 verify.py**, without Python optimizations that disable
assertions, to replay all three fixtures. Its primality-certificate
checker and all verification use only standard Python arithmetic.
