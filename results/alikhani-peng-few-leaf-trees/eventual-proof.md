# Eventual unimodality of tree domination polynomials

**Theorem.** There exists an integer N such that every tree on at least N vertices has a unimodal domination polynomial. This argument does not give an explicit universal cutoff or settle all trees. It has not been formalized in Lean or externally refereed.

## 1. Localizing a possible second rise

Write \(Z(t)=\sum_k d_k t^k\). Give each dominating set \(S\) probability \(t^{|S|}/Z(t)\), and write \(X=|S|\). For an interior rank \(k\), let \(t_k\) be the activity for which \(\mathbb E_{t_k}X=k\). These activities increase strictly with \(k\), since the derivative of the mean with respect to \(\log t\) is \(\operatorname{Var}_t X>0\).

Suppose \(d_{u+1}<d_u\) and \(d_{v+1}>d_v\) for some \(u<v\). The ascent and descent bounds proved at the end of this note put every rank from \(u\) through \(v+1\) in the interval
\[
k-\gamma\ge n/6-O(1),\qquad n-k\ge n/4-O(1),
\tag{1}
\]
where \(\gamma\) is the domination number. Indeed, ascent holds through \(3k\le n+2\gamma+1\), descent holds for \(4k\ge3n+1\), and \(\gamma\le n/2\) because the smaller class of a tree’s bipartition dominates it. Throughout (1), \(t_k\) lies in a fixed compact subinterval of \((0,\infty)\). For example, for \(t<1\), the entropy bound \(\operatorname{Ent}(S)\le n\log 2\) gives \((\mathbb E_t X-\gamma)\log(1/t)\le n\log 2\). The upper endpoint works the same way.

I first prove that, uniformly over these ranks and all trees as \(n\to\infty\),
\[
t_k\,\frac{d_{k+1}}{d_k}=1+o(1).
\tag{2}
\]

**A linear number of free choices.** At any activity in a fixed positive compact interval, the law of \(X\) is a mixture of shifted binomials
\[
Y+\operatorname{Bin}(F,p),\qquad p=\frac{t}{1+t},
\]
in which \(\Pr(F<cn)\le e^{-c'n}\) for constants \(c,c'>0\).

To see this, first suppose there are at least \(n/12\) leaves. Condition on all nonleaf vertices. Every leaf at a selected support is free, and every other leaf is forced. A support with \(l\) leaves, conditional on the statuses of the other nonleaves, has selection odds at least \(t(1+t)^l/t^l\): selecting it releases all its leaves and preserves every exterior domination requirement. Thus the support indicators stochastically dominate independent Bernoulli variables with those odds. For each such variable \(I\), \(\mathbb E e^{-lI}\le e^{-c_0l}\) uniformly in \(l\). This follows from the exponential bound on \(\Pr(I=0)\) for large \(l\), and from \(\Pr(I=1)\) being bounded below for the remaining \(l\). Multiplying these bounds gives the claimed lower tail for \(F\).

If there are fewer than \(n/12\) leaves, there are linearly many degree-two vertices whose neighbors have degree at most two. Indeed, with \(L\) leaves, there are at most \(L-2\) branching vertices, of total degree at most \(3L-6\). Greedily choose linearly many of the eligible degree-two vertices at mutual distance at least three. Each choice removes at most five candidates. Condition on their complement. No closed neighborhood meets two candidates, so each candidate is independently free or forced. It is free whenever both its neighbors are selected. Those neighbor pairs are disjoint. The tilted dominating-set law stochastically dominates independent Bernoulli-\(p\) selection, since it is that product law conditioned on an increasing event. A binomial tail bound again gives the claim.

Two consequences used below are
\[
\operatorname{Var}_t X\ge c_1 n,\qquad
|\mathbb E_t e^{i\theta X}|\le e^{-c_2n\theta^2}+e^{-c_3 n}
\quad (|\theta|\le\pi).
\tag{3}
\]

**The saddle rank has sufficient mass.** Uniformly in (1),
\[
\Pr_{t_k}(X=k)\ge e^{-o(n)}.
\tag{4}
\]
For a proof, pin \(O(n/B)\) vertices to be selected so the remaining components have size at most \(B=\lceil\log n\rceil\). Such a separator is obtained bottom-up by cutting at a vertex whenever its remaining rooted subtree exceeds \(B\), charging that cut to the disjoint subtree just processed. Given the pins, the components are independent. A neighbor of a pin already has its own domination requirement satisfied.

The pinned minimum size is at most \(\gamma+O(n/B)\), by adding the pins to a minimum dominating set. Consequently the pinned distribution also has a compactly bounded activity \(s\) at which its mean is \(k\). Its variance is at most \(nB\), by independence and the component size bound. Some rank \(j\) within \(O(\sqrt{nB})\) of \(k\) therefore has inverse-polynomial probability. Adjacent positive rank probabilities of the pinned law differ by a factor at most \(n2^B\max(s,1/s)\) in either direction. To verify this, work with tuples of component sizes. Each component has interval support and each positive coefficient lies between \(1\) and \(2^B\). Move one nonextreme coordinate one step toward the target rank. There are at most \(n\) choices for the coordinate in reversing this move. Moving from \(j\) to \(k\) costs \(e^{o(n)}\). The pins themselves have probability at least \(p(s)^{O(n/B)}=e^{-o(n)}\). Finally, \(t_k\) maximizes \(d_k t^k/Z(t)\) over \(t>0\), proving (4).

In the binomial mixture, components with \(F<cn\) or \(|Y+pF-k|>\varepsilon n\) contribute exponentially little to ranks \(k,k+1\), by the binomial tail bound. By (4), this is negligible relative to the mass at \(k\). In every remaining component, the ratio of the probabilities at \(k+1\) and \(k\) is
\[
\frac{p(F-k+Y)}{(1-p)(k-Y+1)}=1+O(\varepsilon+n^{-1}).
\]
Letting \(\varepsilon\) tend to zero proves (2).

In particular, along any sequence of proposed counterexamples with \(n\to\infty\), the descent at \(u\) forces \(t_u\ge1-o(1)\), and the subsequent rise at \(v\) forces \(t_v\le1+o(1)\). **Every intervening saddle tends to \(1\).**

## 2. A branch variance bound near activity \(1\)

I use the three root states \(A,B,C\) for selected, unselected and dominated, and unselected and awaiting domination by the parent. Let \(H=A+B+C\), and set
\[
f=\frac{A+B}{H},\qquad b=\frac{B}{A+B}.
\]
In this section \(b\) denotes a branch probability. Allow some vertices to have their own domination requirement already satisfied, as happens after pinning a neighbor.

The following two bounds hold uniformly for \(t\) in a neighborhood of \(1\), including trees with those relaxed requirements:
\[
\operatorname{Var}_t X\le Cn,\qquad
\left|\frac{d}{d\log t}\log\Pr_t(w\in S)\right|=o(\sqrt n)
\quad\text{uniformly in the vertex }w.
\tag{5}
\]

Here is the branch calculation. Use squared Fisher norm \(I=\sum_j(dp_j)^2/p_j\) for a change in the three state probabilities under \(H\), omitting structurally zero states. For the child branches put \(P=\prod_i f_i,\ R=\prod_i b_i,\ y=P/(t+P)\). The parent probabilities are
\[
(1-y,\;y(1-R),\;yR).
\]
At a relaxed parent the last two states merge. With parent activity held fixed, the squared norm of its response is
\[
y(1-y)\Big(\sum_i d\log f_i\Big)^2+
\frac{yR}{1-R}\Big(\sum_i d\log b_i\Big)^2.
\]
The child norm splits into the orthogonal terms
\[
I_i=\frac{f_i}{1-f_i}(d\log f_i)^2+
       \frac{f_i b_i}{1-b_i}(d\log b_i)^2.
\]
Cauchy–Schwarz bounds the parent norm squared by \(\kappa^2\sum_i I_i\) for some uniform \(\kappa<1\). To check strictness, at \(t=1\) we have \(f_i\ge1/2\). The multiplier for the first sum is at most
\[
y(1-y)\sum_i(f_i^{-1}-1)
\le \frac{P\log(1/P)}{(1+P)^2\log2}
\le \frac1{e\log2}<1.
\]
For the second use \(R\sum_i(b_i^{-1}-1)\le1-R\), the probability bound for exactly one failure in independent trials, and \(f_i^{-1}\le\min(2,1/P)\). The multiplier is at most \(\min(2P,1)/(1+P)\le2/3\). Both estimates remain strictly below one on a fixed neighborhood of \(1\), using \(f_i\ge t/(1+t)\). A structural zero in \(R\) removes the second term.

Varying the parent activity itself adds norm at most \(1/2\). Taking the Euclidean norm over all vertices in the recursion gives
\[
\sum_w I_w\le \frac{n}{4(1-\kappa)^2}.
\tag{6}
\]
To pass from messages to the full law, generate the states from the root downward. Given state \(A\), the child states are independent \(H_i\)-states. Given \(B\), they are independent fully dominated child states conditioned on at least one selected child. That conditioning event has probability bounded below, since \(b_i\le1/(1+t)\). At a relaxed vertex the condition is unnecessary. Given \(C\), every child state is \(B\). Conditioning a score on an event of probability at least \(\eta\) increases its Fisher information by at most a factor \(1/\eta\), by conditional variance. Thus the conditional information at each transition is at most \(C\sum_i I_i\). The chain rule and (6) bound the full information by \(Cn\). The full score is \(X-\mathbb E X\), proving the variance bound in (5).

One refinement gives the second assertion of (5). Let \(L\) be the limiting supremum of \(\sqrt{I_{\rm root}/n}\) over these trees and activities. It is finite by (6). Split the children into subtrees of size at most \(K\) and larger ones. The combined contribution of the small children to the parent norm is bounded by a constant depending only on \(K\), regardless of their multiplicities. Indeed, there are finitely many such branch types. Every \(f_i\) not identically one is bounded away from one, so if there are \(m\) such small children, the first squared response is bounded by \(C_K m^2(1-c_K)^m\). In the second response either \(R\) is structurally zero or its product decays exponentially in the number of small children, while their summed logarithmic derivatives grow at most linearly. The large children contribute at most \(\kappa(L+\varepsilon)\sqrt n\) once \(K\) is sufficiently large. Dividing by \(\sqrt n\) and taking limits gives \(L\le\kappa L\), hence \(L=0\). Rerooting at \(w\) now proves (5), since its selection probability is \((A/H)/f\) and both numerator and denominator are bounded below.

## 3. Strict curvature where a second rise would have to occur

Consider any sequence of trees and ranks with \(n\to\infty\) and \(t_k\to1\). At activity \(t_k\), the centered size \((X-k)/\sqrt n\) is asymptotically Gaussian along every subsequence on which its variance converges.

To verify this, pin a slowly growing number of separating vertices to make every remaining component \(o(n)\) in size. The separator construction above permits \(O(m)\) pins with maximum component size \(O(n/m)\). By (5), \(m\to\infty\) can be chosen slowly enough that the log-probability of all these pins has derivative \(o(\sqrt n)\). Indeed, reveal them successively: each remaining component is a tree with relaxed requirements at neighbors of earlier pins, exactly the class covered by (5).

It follows that the pinned and unpinned means differ by \(o(\sqrt n)\), and their centered Laplace transforms at scale \(1/\sqrt n\) differ by a factor \(1+o(1)\). For the latter statement, integrate the log-probability derivative from \(\log t_k\) to \(\log t_k+z/\sqrt n\) for fixed real \(z\).

The pinned size is a sum of independent component sizes. For a component of order \(h\), integrating the variance bound in (5) at nearby activities gives a third absolute centered moment \(O(h^{3/2})\). Thus the sum of these moments is \(o(n^{3/2})\). The independent-sum central limit theorem applies along subsequences of convergent normalized variance. The same variance bound gives uniform exponential moments at scale \(1/\sqrt n\), so the Laplace-transform comparison transfers the Gaussian limit and its variance to the original tree. By (3), every limiting variance \(\sigma^2\) is strictly positive.

Write \(p_j=\Pr_{t_k}(X=j)\). Fourier inversion at the mean now gives
\[
n^{3/2}(p_{k-1}-2p_k+p_{k+1})
\longrightarrow -\frac1{\sqrt{2\pi}\,\sigma^3}
\]
along each such subsequence. In detail, the second difference inserts \(2\cos\theta-2\) in the inversion integral. Set \(\theta=z/\sqrt n\), use the Gaussian limit for the centered characteristic function, and apply (3) for domination. The negative limit gives \(2p_k>p_{k-1}+p_{k+1}\), hence by AM–GM
\[
d_k^2>d_{k-1}d_{k+1}.
\]

This rules out the proposed descent followed by a rise: by (2), all saddles between those two steps tend to \(1\), whereas strict log-concavity makes the successive coefficient ratios decrease there. This proves eventual unimodality for arbitrary trees.

## Rank bounds used in Section 1

Let `b(S)` be the number of individually deletable vertices of a dominating k-set S in a tree of order n≥2, and let `d_k` count such sets. Double-counting one-step deletions gives (n−k+1)d_(k−1) = Σ b(S).

- Ascent. For each domination requirement x whose set N[x]∩S contains only deletable vertices, that set has at least two members. Pick a pair in it, choosing x as one member if x∈S. Draw a conflict edge for that pair: its route in the tree is one edge through x if x∈S, or a length-two path with the unique internal omitted vertex x otherwise. Delete duplicates. These routes are pairwise internally vertex-disjoint and share only endpoints, so the conflict graph is a forest. Its larger color class of deletables, of size at least b(S)/2, can be removed while preserving domination. Hence b(S)≤2(k−γ), yielding d_(k−1)≤d_k for 3k≤n+2γ+1.
- Descent. An indispensable selected vertex has a witness x with N[x]∩S equal to that vertex alone. At most n−k such vertices have an omitted witness, by distinctness. For any remaining indispensable v, v itself is its only witness, and any fixed neighbor w(v) is omitted. Replace v by w(v); the new set S' is a dominating k-set, and the pair (S',v) uniquely recovers S with v omitted in S'. There are at most (n−k)d_k such pairs. Thus Σ b(S)≥(3k−2n)d_k, yielding d_(k−1)≥d_k for 4k≥3n+1.

These are comparisons of ranks k−1 and k. Adjust by one when writing the step k→k+1; the O(1) allowances in the asymptotic localization are unchanged.
