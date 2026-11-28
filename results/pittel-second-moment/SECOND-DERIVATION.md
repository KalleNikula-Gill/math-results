# Disproof of Pittel's nearly balanced stable-matching second-moment conjecture

**Theorem.** Fix any sequence of integers 1≤d=d_n=o(n). In the uniformly random complete strict preference model with side sizes n and N=n+d, let S_n be the number of stable matchings. Put L=log(N/d) and R=n/(dL). There is an absolute c>0 such that, eventually along every such sequence,
[
\frac{\mathbb E[S_n^2]}{(\mathbb E[S_n])^2}
\ge c\min\{R,n/R\}
=c\min\{n/(dL),dL\}\longrightarrow \infty .
]
In particular d_n=⌊n^{3/4}⌋ is a concrete counterexample sequence, with diverging ratio at least a constant multiple of n^{1/4}/log n. This proof uses no first-moment asymptotic as an input.

Write M_n=n!\binom{N}{n} for the number of candidate matchings, let M be a fixed one, and let P_1=\Pr(M\text{ stable}). Define \(\mathcal B=\operatorname{Beta}(d,n+1)\), so
[
\frac{M_n\mathcal B}{(n-1)!}=\frac nd. \tag{0}
]
Along the sequence, L→∞, R→∞, dL/n→0, and dL²/n→0; all follow by taking q=n/d→∞ and L=log(1+q).

## 1. Joint stability with prescribed comparisons

Generate both sides' preferences by independent uniform [0,1] scores for each legal pair in each direction; smaller is preferred. Label M as assigning i to i for i=1,…,n, and use only competing matchings M' that assign i to π(i) for π∈S_n on the same n larger agents. This subset suffices for a lower bound.

Choose disjoint sets K_+,K_- of sizes k,l, and let π have no fixed point in either set, preserving both sets, and be the identity elsewhere. Put m=k+l and h=n-m. On K_+ require each smaller agent to prefer its M assignment and each larger agent its M' assignment; on K_- require the reverse. These comparisons prevent any edge in M∪M' from blocking: for each noncommon edge, exactly one endpoint prefers that assignment to its other assignment.

Condition on the assigned scores x_i,x_i' and y_j,y_j', where a fixed point uses the same score for both matchings in each direction. For (i,j) with j≤n outside M∪M', the conditional probability of blocking neither is exactly
[
1-x_i y_j-x_i' y_j'+\min(x_i,x_i')\min(y_j,y_j').
]
The two possible blocks are rectangles in the fresh score pair. Their union is contained in the rectangle of side lengths b_i=max(x_i,x_i') and t_j=max(y_j,y_j'), so this probability is at least 1−b_i t_j, regardless of the two orientation groups. For each larger agent j>n, unmatched in both matchings, its pair with i must have its smaller agent score at least b_i, a factor 1−b_i. All these unused-pair factors are independent conditional on the assigned scores.

In each moved smaller agent's ordered region, integrate the better score over [0,b_i] with original density 1, contributing b_i; the analogous larger agent contributes t_j. Fixed ones have just one score. Multiply by the extra factors 1−b_i t_j even on M∪M' to lower-bound the product further. Thus, for each prescribed comparison event, its joint stability probability is at least
[
\int_{[0,1]^n} \left[\prod_{i\in K_+\cup K_-} b_i\right]
\left[\prod_{i=1}^n(1-b_i)^d\right]
F_0(b)^{n-m}F_1(b)^m\,db,
\qquad F_a(b)=\int_0^1 t^a\prod_{i=1}^n(1-b_i t)\,dt. \tag{1}
]
The ordered comparisons are built into the score integration; there is no additional ordering-probability factor.

## 2. Uniform lower bound for small moved groups

Put B=Σ_i b_i and w_i=b_i/B. With the weight ∏_{moved i}b_i, the radial density is B^{n+m−1}dB/(n+m−1)! and the normalized shape is Dirichlet with parameters 2 at moved vertices and 1 elsewhere, subject to b_i≤1. Its expected ∑w_i² is
[
\frac{2n+4m}{(n+m)(n+m+1)}\le\frac6n.
]
Restrict the shape to ∑w_i²≤12/n, of probability at least 1/2. Restrict B to I=[L−log16,L+log3]. Then max b_i≤B\sqrt{12/n}<1/2 eventually, and Q=∑b_i²≤12B²/n. This shape region is inside the original b-box.

For 0≤u≤1/2, log(1−u)≥−u−u². Therefore \(\prod_i(1-b_i)^d\ge e^{-dB-dQ}\ge c_0 e^{-dB}\), since dL²/n→0. Similarly \(\prod_i(1-b_i t)\ge e^{-Bt}(1-Q t^2)\). Write \(J_a(B)=\int_0^1 t^a e^{-Bt}\,dt\). For a=0,1, uniformly on I, eventually J_a≥1/(2B^{a+1}) and J_{a+2}≤(a+2)!/B^{a+3}. Hence
[
 F_a\ge J_a-QJ_{a+2}\ge(1-144/n)J_a.
]
With G=1−e^{-B} and \(r_B=B e^{-B}/G\), explicit integration gives J_0=G/B, J_1=(G/B²)(1−r_B). On I, eventually B≤2L, e^{-B}≤16d/N and G≥1/2, so r_B≤64dL/N→0. For m≤2R, m r_B≤128, and hence \((1-r_B)^m\) is bounded below by an absolute positive constant, as is \((1-144/n)^n\).

Combining with the radial factor, (1) is at least
[
\frac{c_1}{(n+m-1)!}\int_I \frac{e^{-dB}(1-e^{-B})^n}{B}\,dB.
]
The substitution z=e^{-B} turns the same integral without B^{-1} on all B≥0 into \(\mathcal B\), with normalized z a Beta(d,n+1) variable Z. Let μ=E[Z]=d/(N+1). Its second moment is ≤2μ², so by Cauchy–Schwarz \(\Pr(Z\ge\mu/2)\ge1/8\). By Markov \(\Pr(Z>16\mu)\le1/16\). The interval [μ/2,16μ] lies in [d/(3N),16d/N]=exp(−I), so the Beta mass of exp(−I) is at least 1/16. Since B≤2L on I, we obtain
[
 \Pr(M,M'\text{ stable with prescribed comparisons})
 \ge \frac{c_2\mathcal B}{(n+m-1)!L}\qquad(m\le2R), \tag{2}
]
uniformly along the sequence.

## 3. Elementary upper bound on the first moment

Conditioning on smaller-side assigned scores x_i gives
[
P_1=\int_{[0,1]^n}\prod_i(1-x_i)^d\prod_{j=1}^n\left[\int_0^1\prod_{i\ne j}(1-x_i y)\,dy\right]dx.
]
Write X=Σ_i x_i and H(s)=\int_0^1 e^{-s y}dy. The jth bracket is at most H(X−x_j). If X≥2, then H(X−x_j)≤H(X)X/(X−x_j)≤H(X)e^{2x_j/X}; if X<2, H(X−x_j)≤e^{x_j}H(X) directly. In either case the product is ≤e²H(X)^n. Bound \(\prod_i(1-x_i)^d\le e^{-dX}\) and extend the radial simplex to all nonnegative x. It follows that
[
 P_1\le \frac{e^2}{(n-1)!}\int_0^\infty e^{-dX}(1-e^{-X})^n\frac{dX}{X}.
]
For X≥L/2, this integral is ≤2\mathcal B/L. For 1≤X<L/2, use 1/X≤1, and the normalized Beta variable from above: by Markov, \(\Pr(Z\ge e^{-L/2})=O(\sqrt{d/N})=o(1/L)\). Finally for X≤1, \((1-e^{-X})^n/X\le(1-e^{-1})^{n-1}\) because 1−e^{-X}≤X. This part is exponentially small compared with \(\mathcal B/L\), as integrating Beta density on [d/(2N),d/N] gives \(\mathcal B\ge(d/(2N))^d(1-d/N)^n=\exp(-O(dL))\) and dL=o(n). We conclude
[
 P_1\le\frac{c_3\mathcal B}{(n-1)!L},\qquad \mathbb E[S_n]=M_nP_1\le c_3R \tag{3}
]
by (0).

## 4. Sum disjoint comparisons and conclude

Set T=⌊min(R,\sqrt n)⌋. For each 2≤k,l≤T the count of triples (K_+,K_-,π) is
[
\frac{n!}{h!k!l!}D_kD_l\ge\frac{n!}{9h!},
]
where D_s≥s!/3 for s≥2 by the alternating inclusion-exclusion formula for derangements. For fixed π, distinct prescribed comparisons are disjoint: each moved agent's strictly preferred assignment uniquely determines its orientation group. Across different π we just count different matching partners. Thus (2) and (3) give a lower bound on that size pair's contribution to \(\mathbb E[S_n\mid M\text{ stable}]\), of an absolute constant times
[
\frac{n!}{(n-m)!}\frac{(n-1)!}{(n+m-1)!}
=\prod_{i=0}^{m-1}\frac{n-i}{n+i}\ge c_4>0.
]
The last bound is uniform since m≤2\sqrt n and the logarithm is bounded below by −3Σ_i i/n once i/n≤1/2. There are (T−1)² size pairs. By symmetry across all M_n matchings,
[
\frac{\mathbb E[S_n^2]}{(\mathbb E[S_n])^2}
=\frac{\mathbb E[S_n\mid M\text{ stable}]}{\mathbb E[S_n]}
\ge \frac{c_5(T-1)^2}{R}
\ge c\min\{R,n/R\}.
]
Both R and n/R=dL diverge along every stated sequence, proving the theorem.
