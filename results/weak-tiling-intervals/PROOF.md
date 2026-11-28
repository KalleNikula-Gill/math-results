# A counterexample to weak tiling implying ordinary tiling for finite unions of intervals

**Claim.** There is an explicitly specified bounded union of 89 separated nondegenerate intervals \(\Omega\subset\mathbb R\) and a positive locally finite Borel measure \(\nu\) such that
\[
 1_\Omega*\nu=1_{\mathbb R\setminus\Omega}\quad\text{a.e.},
\]
but \(\Omega\) does not tile \(\mathbb R\) by ordinary translations. This gives a negative answer to Kolountzakis–Lev–Matolcsi Problem 4.2.

## 1. Two cyclic masks with a common fractional but no common binary complement

Work in \(G=\mathbb Z_4\times\mathbb Z_9\times\mathbb Z_{25}\cong\mathbb Z_{900}\), with the isomorphism sending an integer to its three residues. Define
\[
 \begin{split}
 A_1&=\{0,1\}\times\{0,1,2\}\times\{0,5,10,15,20\},\\
 A_2&=\{0,2\}\times\{0,3,6\}\times\{0,1,2,3,4\}.
 \end{split}
\]
Both have cardinality 30 and contain zero.

For \(x=(x_2,x_3,x_5)\in G\), write \(h_p(x_p)\in\{0,1,2\}\) for its truncated \(p\)-valuation: 0 if \(p\nmid x_p\), 1 if \(p\mid x_p\) but \(x_p\ne0\bmod p^2\), and 2 if \(x_p=0\bmod p^2\). Let \(w(x)\) depend only on \(h=(h_2,h_3,h_5)\), by the following table of \(240w\); unlisted entries are zero.

| \(h\) | \(240w\) |
|---|---:|
| \((0,0,0)\) | 10 |
| \((0,1,0)\) | 8 |
| \((0,1,1),(0,1,2)\) | 12 |
| \((0,2,0)\) | 8 |
| \((1,0,0),(2,0,0)\) | 10 |
| \((1,1,1),(2,1,1)\) | 45 |
| \((1,2,1)\) | 60 |
| \((2,2,2)\) | 240 |

Thus \(w\ge0\) and \(w(0)=1\). The exact convolution identities are
\[
 1_{A_1}*w=1_{A_2}*w=1\quad\text{on }G.
\]
Here is a finite algebraic check. In \(\mathbb Z_{p^2}\) let \(R_{p,i}\) be the sum of the characters of exact order \(p^i\) for \(i=0,1,2\). Then \(R_{p,0}=1\); \(R_{p,1}=p-1\) on \(h_p\ge1\) and \(-1\) otherwise; \(R_{p,2}=p(p-1),-p,0\) on \(h_p=2,1,0\), respectively. The displayed table is exactly
\[
 240\,(30w)=240+\sum_{i=(i_2,i_3,i_5)} b_i\,R_{2,i_2}(x_2)R_{3,i_3}(x_3)R_{5,i_5}(x_5),
\]
where the nonzero coefficients are
\[
\begin{array}{c|rrrrrrrrrr}
i&011&022&101&111&120&121&122&202&212&222\\ \hline
b_i&60&9&40&40&8&8&9&10&10&10 .
\end{array}
\]
The identity with the table can be checked on its \(3^3=27\) valuation cells using the three displayed character sums. On any character in one of these ten products, both masks vanish. Indeed the left mask vanishes exactly when \(i_2=1\) or \(i_3=1\) or \(i_5=2\); the right mask when \(i_2=2\) or \(i_3=2\) or \(i_5=1\). This follows from the elementary finite geometric sum of a low digit \(\{0,\ldots,p-1\}\), respectively a high digit \(p\{0,\ldots,p-1\}\), in \(\mathbb Z_{p^2}\). Each tuple in the table satisfies both alternatives. Thus every nonconstant term is killed by both convolutions, and the constant mean \(1/30\) becomes 1. Alternatively, counterexample_cert.py checks each of the 1800 equations by exact integer summation, independently of the Fourier argument.

There is no common binary complement \(B\subset G\). Its size would be \(900/30=30\). The character of order 2 on the first coordinate is nonzero on \(A_2\), so \(1_B\) would have zero Fourier coefficient there. The character of order 4 on that coordinate is nonzero on \(A_1\), so \(1_B\) would have zero coefficient there as well. Writing \(b_j\) for the number of points of \(B\) in first-coordinate residue \(j\), the latter gives \(b_0=b_2\), \(b_1=b_3\) and the former gives \(b_0+b_2=b_1+b_3\). All four counts would be equal, contradicting \(4\nmid30\).

## 2. Explicit interval mask and positive weak complement

For \(i=1,2\), let \(D_i\subset\{0,2,\ldots,1798\}\) be twice the canonical integer representatives in \(\{0,\ldots,899\}\) of the cyclic mask \(A_i\) under CRT. Let
\[
 D_3=(D_1\setminus\{0\})\cup\{1800\},\qquad
 t_0=0,\quad t_1=\sqrt2/10,\quad t_2=\sqrt3/10,\quad t_3=1.
\]
Define \(\Omega\), up to endpoints, by
\[
 \Omega=\bigcup_{i=1}^3\;\bigcup_{d\in D_i}(d+t_{i-1},d+t_i).
\]
At any junction of adjacent pieces, join them into a single interval if they touch; taking interiors or closures of the resulting components changes finitely many points and does not affect any a.e. claim. The components then are separated by positive gaps. In particular each of the thirty distinct even cells from \(D_1\) has a first-phase interval and distinct such cells have a gap of at least 1, so there are at least thirty nondegenerate components. The tile is bounded and \(|\Omega|=30\), since each fractional phase sees thirty cells.

On integers extend \(w\) by
\[
 \widetilde w(n)=w(\lfloor n/2\rfloor\bmod900)
\]
using the CRT identification. It is nonnegative, 1800-periodic, and \(\widetilde w(0)=1\). In each integer parity class, convolution with any \(D_i\) is 1: divide shifts by two to recover the cyclic identities, and the altered element of \(D_3\) is congruent to zero modulo 1800. Consequently \(\mu=\sum_{n\in\mathbb Z}\widetilde w(n)\delta_n\) satisfies \(1_\Omega*\mu=1\) a.e. (use the relevant mask on each fractional phase). The measure \(\nu=\mu-\delta_0\) is still positive and locally finite, and has the required complement equation.

## 3. Why no ordinary real-line translation tiling can evade the cyclic obstruction

We give the necessary periodicity-and-rationality reasoning explicitly.

**Existence of a periodic ordinary tiling if any ordinary tiling exists.** This holds for any fixed finite union of nondegenerate separated intervals on the line. Normalize its leftmost endpoint to zero, let \(L\) be its diameter and \(\ell>0\) its shortest component length. Distinct starts of translates in a tiling are separated by at least \(\ell\), since their leftmost intervals otherwise overlap in positive measure. They are unbounded in both directions and any two consecutive starts have a gap at most \(L\), since no earlier start can cover beyond its own \(L\)-reach. All component intervals together give a locally finite chain of abutting intervals covering the line: positive gaps and overlapping interiors both contradict tiling a.e. Each start is a component boundary. Thus any consecutive start gap is the sum of at most \(L/\ell\) component lengths, so the possible gaps form a finite alphabet. Whether the start-to-next-start interval is covered exactly once is a finite-window test on these gaps: only the starts within distance \(L\) to its left and its current endpoint matter; there are at most a fixed \(M\) preceding starts by separation. Choose \(M\) with \(M\ell>L\). Make the finite directed overlap graph of valid gap windows. A bi-infinite admissible gap sequence supplies a directed cycle (some state repeats along its forward walk), whose repetition produces an admissible periodic gap sequence. This gives an ordinary periodic tiling.

Assume such a periodic tiling of our \(\Omega\), of period \(T>0\), and translate its set of starts to contain zero. Let \(W\) be the finite ordinary comb of starts on the period circle \(\mathbb R/T\mathbb Z\), and \(f_T\) the periodization \(\sum_m1_\Omega(\cdot+mT)\). Then \(f_T*W=1\), and integrating gives \(T=30|W|\), an integer. Let \(P\) be the signed endpoint measure of \(\Omega\) on this circle, so \(P*W=0\) by distributional differentiation.

**All periodic starts are rational modulo \(T\).** The subgroup of the circle generated by the finitely many endpoints and the finitely many starts is a finitely generated abelian group, isomorphic to \(\mathbb Z^r\times C\) with finite cyclic torsion \(C\). View \(P,W\) in its complex group ring; equality there follows from equality of the distinct point atoms. Fourier-decompose on \(C\). In each character the product is zero in a Laurent polynomial integral domain. Hence multiplying \(P\) by any single free-coset part \(W_v\) of \(W\) also gives zero: if \(P\)'s factor is not zero, \(W\)'s factor is identically zero, thus every free monomial coefficient vanishes. Each nonnegative \(f_T*W_v\) is therefore constant, since its derivative is zero. The torsion-coset part containing the anchor at zero contributes a constant at least 1, by domination of \(f_T\) and the fact \(f_T\ge1\) on a set of positive measure. The constants sum to 1. All other \(W_v\) have zero mass (any positive mass gives positive integral against \(f_T\)), so all starts are torsion in the circle. Since \(T\) is integer, they are rational.

**The starts are actually integers.** Split \(W\) according to its rational fractional classes \(r\bmod1\), well-defined since \(T\) is integer. Endpoint phases modulo 1 belong to \(\{0,t_1,t_2\}\), whose pairwise differences are irrational. In \(P*W\), atoms arising from different rational classes \(r\) of starts cannot coincide: coincidence would give \(r+t_j=r'+t_{j'}\bmod1\), hence \(j=j'\) and \(r=r'\). Thus each class part \(W_r\) separately has zero derivative convolution with \(f_T\). The same positive-constant argument, using the anchor in class 0, leaves only integer starts.

Let \(b:\mathbb Z\to\{0,1\}\) be that integer-start indicator. On each of the three fractional phases, ordinary tiling gives \(1_{D_i}*b=1\). Subtract the identities for \(D_1\) and \(D_3\). The single moved tile-cell gives \(b(n-1800)=b(n)\) for every integer \(n\). Thus restricting to even starts and dividing by two gives a binary weight on \(\mathbb Z_{900}\) that is a simultaneous complement for \(A_1,A_2\) (both even-mask identities apply to even rows). Section 1 proved that no such complement exists. This contradiction proves that \(\Omega\) fails to tile ordinarily.
