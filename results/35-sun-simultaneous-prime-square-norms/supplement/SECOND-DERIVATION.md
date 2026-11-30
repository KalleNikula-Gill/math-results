# Simultaneous prime-square counterexamples to six conjectures of Sun

There are infinitely many primes \(P\) for which none of the seven residual families
\[
  P^2-m4^j,\qquad m\in\{1,2,3,5,6,17,65\},\quad j\ge0,
\]
is a sum of two squares or a value of \(u^2+2v^2\). The primes can be required to lie in any one fixed reduced arithmetic progression. This disproves the six original statements in the last section simultaneously.

If \(C,A\) are absolute Linnik constants such that every reduced class modulo \(M\) has a prime \(\le C M^A\), then the construction gives at least
\[
  X^{1/A}\exp\big(-O(\log X/(\log\log X)^2)\big)
\]
such primes up to \(X\) for every sufficiently large \(X\). The implied constant can depend on the prescribed progression. No conjectural estimates are used.

## 1. A common supply of inert primes with small orders

Let \(E=\mathbb Q(i,\sqrt 2,\sqrt 3,\sqrt 5,\sqrt{13},\sqrt{17})\). Its degree is \(64\) by independence of the six rational squareclasses. Call an odd prime \(q\) useful if its Frobenius in \(E\) fixes the five real square roots and negates \(i\). Ignore ramified primes. Thus each \(m\in\{1,2,3,5,6,17,65\}\) is a nonzero square modulo \(q\), whereas \((-1/q)=(-2/q)=-1\). If \(q\) divides either norm \(u^2+v^2\) or \(u^2+2v^2\), reduction modulo \(q\) forces both coordinates divisible by \(q\). An integer of exact \(q\)-adic valuation one cannot be such a norm, nor can zero satisfy that condition.

For each fixed odd \(k\) coprime to \(3\cdot5\cdot13\cdot17\), put \(K_k=\mathbb Q(\zeta_k,2^{1/k})\). This is Galois, and its degree over the cyclotomic base divides odd \(k\): each automorphism over the base sends \(2^{1/k}\) to a \(k\)-th-root-of-unity multiple. The base is unramified at \(2,3,5,13,17\). If \(K_k\cap E\ne\mathbb Q\), this intersection, a subfield of a multiquadratic extension, contains a quadratic field. Each nontrivial quadratic subfield of \(E\) is ramified at one of those five primes, so cannot lie in the cyclotomic base. It also cannot lie in \(K_k\), because otherwise its compositum with the base would give a degree-two subextension in the odd-degree extension. Therefore \(K_k\cap E=\mathbb Q\).

By Chebotarev the useful primes that split completely in \(K_k\) have natural prime density
\[
  \delta_k=\frac1{64[K_k:\mathbb Q]}\ge\frac1{64 k\varphi(k)}.
\]
Indeed the desired Frobenius is a single conjugacy class in the product of the Galois groups. For those primes \(q\), the congruence \(q\equiv1\bmod k\) holds and \(2\) is a \(k\)-th power modulo \(q\). Thus \(k\) divides the index \(I_q=(q-1)/\operatorname{ord}_q(2)\). Chebotarev and partial summation show that the reciprocal-prime sum for this fixed set is \((\delta_k+o(1))\log\log z\). Since \(I_q=\sum_{k\mid I_q}\varphi(k)\), for every fixed \(H\) we have
\[
\liminf_{z\to\infty}\frac{\sum_{q\le z,\ {\rm useful}}1/\operatorname{ord}_q(2)}{\log\log z}
 \ \ge\ \sum_{\substack{k\le H\\(k,6630)=1}}\varphi(k)\delta_k
 \ \ge\ \frac1{64}\sum_{\substack{k\le H\\(k,6630)=1}}\frac1k.
\]
The right side is unbounded. The possible overlap of the splitting sets is counted precisely by the totient identity. Only fixed fields are used before passing to the limit.

## 2. Simultaneous exact-valuation covering

Take \(z=\log X/(\log\log X)^2\) and \(L=\lceil\log_2 X\rceil\). We will obstruct every labelled pair \((m,j)\) from the seven coefficient choices and \(0\le j\le L\). Omit the finitely many useful primes dividing the modulus of any prescribed progression.

For each useful \(q\le z\), choose independently and uniformly a coefficient \(m\) and an exponent residue \(r\bmod d_q\), where \(d_q=\operatorname{ord}_q(2)\). Fix one square root \(b_m\) of \(m\) modulo \(q\), prescribe \(P\equiv b_m2^r\bmod q\), and choose a uniform lift modulo \(q^2\). For a fixed target pair \((m,j)\), the matching coefficient and \(r\equiv j\bmod d_q\) ensure \(P^2\equiv m4^j\bmod q\). Exactly one of the \(q\) lifts remains a root modulo \(q^2\), since the derivative \(2P\) is nonzero modulo \(q\). Hence the probability of an exact valuation-one certificate on the target is at least \((1-1/q)/(7d_q)\). (Additional incidental coverage is not needed.)

By independence across \(q\), the expected number of missed labels is at most
\[
  7(L+1)\exp\left(-\sum_{\substack{q\le z\\\text{useful}}}\frac{1-1/q}{7d_q}\right)
   = o(z/\log z).
\]
The equality follows from the unbounded reciprocal-order coefficient: for example, eventually the exponent is at least \(10\log\log z\) in absolute value. One assignment leaves at most this many missed labels. Equivalently, greedily choosing a residue that covers as many remaining labels as possible at each \(q\) attains at least the average reduction and gives the same bound.

Useful primes alone have density \(1/64\) by Chebotarev in \(E\), so there are enough fresh ones in \((z,2z]\). For each missed pair \((m,j)\), assign a distinct such \(q\) and prescribe a nonzero root of \(P^2\equiv m4^j\bmod q\) and any non-root lift modulo \(q^2\). All constraints are reduced and coprime, including the fixed progression. CRT gives a reduced class modulo \(M\) with \(\log M=O(z)\) by the prime number theorem. Every positive integer \(P\le X\) of this class has all seven norm failures: a nonnegative residual would have \(m4^j\le P^2\le X^2\), hence \(j\le L\), and that label has just been excluded by its prime-square valuation.

## 3. Infinitely many primes in the constructed classes

For large \(X\) choose a prime \(r\) within constant factors of \((X/C)^{1/A}/(2M)\), not exceeding that quantity, by Bertrand's theorem. Then \(r>2z\) and \(r\nmid M\), since \(M=X^{o(1)}\) and has only the known small factors apart from the fixed modulus. For each nonzero class modulo \(r\), combine it with the constructed class modulo \(M\). Linnik supplies a prime at most \(C(Mr)^A\le X\) in each reduced class. The primes are distinct by their different residues modulo \(r\), giving the claimed count of counterexample primes. Fixed finite exceptions may be discarded.

## 4. Exact applications

- **A301452:** every integer \(n>1\) is conjectured to have \(n^2=u^2+2v^2+m4^j\) with \(m\in\{2,3\}\). Both arms fail.
- **A300510:** every integer \(n>1\) is conjectured to have \(n^2=u^2+v^2+(a^2+1)4^j\) with \(a\in\{1,2\}\). The coefficient set is \(\{2,5\}\), and both fail.
- **A302920:** every prime \(P\) is conjectured to have \(P^2=u^2+2v^2+3\cdot2^e\). Split \(e=2j\) or \(e=2j+1\), giving the two excluded coefficients \(3,6\).
- **A300448, conjectures 1–3:** each conjectures that every \(n\ge1\) has \(n^2=u^2+v^2+m4^j\), for its respective coefficient set \(\{1,2,5\}\), \(\{1,5,17\}\), or \(\{1,5,65\}\). All of these coefficients are excluded.

The original coordinates and exponents are nonnegative; the norm obstruction even excludes arbitrary signed integer coordinates.

## 5. A scalable family for the integer-domain statements

We may require additionally \(P\equiv2\bmod49\) and \(P\equiv2\bmod169\) as a fixed reduced progression. Then \(4P^2-2\) has exact valuation one at \(7\), inert for both norms, and \(4P^2-3\) has exact valuation one at \(13\), inert for \(u^2+2v^2\). For every integer \(a\ge0\), the integer \(n=2^aP\) is a counterexample to all five statements with integer \(n\) (not the prime-domain A302920). Indeed if \(j\ge a\) the residual is \(4^a\) times an excluded residual for \(P\); division by \(4\) preserves norm membership, since a sum of either type divisible by \(4\) has both coordinates even. If \(j<a\), divide off \(4^j\) and write \(b=a-j\ge1\). The residual becomes \(4^bP^2-m\). For the two-square norm and \(m\) odd in our lists, \(m\equiv1\bmod4\), so this is \(3\bmod4\); for \(m=2,b\ge2\) it is \(6\bmod8\). For the \(u^2+2v^2\) norm, \(m=3,b\ge2\) gives odd residue \(5\bmod8\), and \(m=2,b\ge2\) gives valuation one at \(2\) with odd unit \(7\bmod8\). Both are impossible (division by a factor \(2\) preserves membership for \(u^2+2v^2\)). The two remaining \(b=1\) cases were eliminated by the added congruences.
