# The leading constant in odd-cycle stacking

**Theorem.** Let n→∞ and S_n=5·2^(n−1)−3. Then
[
 S_n le operatorname{stack}(C_{2n+1}) le S_n+O(n2^{2n/3}).
]
In particular the limit of the stacking number divided by 2^n is 5/2. The error term is not eliminated; the exact finite-n conjecture remains open.

The ingredients from this project used below are: (i) the uniform lower-bound obstruction at mass S_n−1 (computer-assisted certificate), (ii) the adjacent-purse theorem: with any two adjacent piles and at most one pebble elsewhere, total ≥S_n suffices (explicit recipes plus exact seven-region integer checks). The remaining argument is independent of the details of those recipes.

## 1. Concentration of any large losing configuration

A pile of x≥2 can cover every site in its radius-R ball with two pebbles, where R=⌊log₂(x+6)⌋−3: two per site at distance j cost 2·2^j each, and on a cycle there are at most two sites at every positive distance. A configuration with ≥2 at every vertex stacks by eliminating leaves inward along a spanning tree. For an even leaf count send all pairs toward its parent. For 2s+1≥3 send s pairs, then move one pebble back by spending two at that parent, and move the resulting leaf pair to the parent. The parent has at least its original two on entry and loses no net mass in the odd case. This also shows a single pile ≥8·2^n−6 suffices on the C_(2n+1), regardless of the rest.

Let P be a largest pile at vertex 0 in a losing configuration and Q any pile at distance d≥1. If R(P)+R(Q)≥2n−d, their two balls cover the entire cycle: each of the two arcs between the centers has length at most 2n+1−d, and only its internal vertices require coverage. Cover disjoint portions by the corresponding piles, so every vertex acquires ≥2. Consequently when Q≥2, R(P)+R(Q)≤2n−d−1; using x+6<2^(R(x)+4) yields
[
 (P+6)(Q+6)<128·2^{2n-d}.
]
For Q≤1 the same strict bound follows from P<8·2^n−6. Thus for M=P/2^n, Q/2^n≤min(M,128·2^(−d)/M). If M≤1/16, split the sum over distances at K=⌊log₂(128/M²)⌋. Allowing two sites at each distance and extending the geometric tail to infinity yields T/2^n≤M(19−4log₂M)≤35/16; the last inequality uses monotonicity on 0<M≤1/16. For n≥4 and T≥S_n−1, this is impossible. Hence P>2^n/16 and
[
 sum_{mathrm{dist}(0,v)>R}c(v)<4096·2^{n-R}
]
for any radius R<n.

## 2. Replacing the internal flow on an interval

Let I=[a,b] be a consecutive path interval in a cycle with m=b−a+1≥2 vertices. All coordinates here use the unwrapped order of this interval. Outside I there are only singleton or empty sites. Suppose the total mass inside and outside I is T, and some pile inside I has size ≥B=(8m+3)2^(m−1). If T≥S_n+B+2, the configuration stacks.

**Surrogate.** Set aside B ordinary tokens at the named pile. For the remaining core vector c^0, move its mass conceptually to the two neighboring integer sites k,k+1 bracketing its center of mass. Give the right site ∑(i−k)c_i^0 tokens and the left the rest; both are integers. If the mean is an endpoint use just that endpoint. For every convex function f on the real interval, in particular for linearly interpolated convex data on the integer sites,
[
 sum c_i^0 f(i) ge sum widehat c_i f(i).
]
Indeed the straight line through f(k),f(k+1) is a lower bound at all integer sites. Adjust this surrogate by removing 0,1 or 2 from a populated virtual pile so that its alternating charge ∑(−1)^i c'_i equals the **full actual core's** alternating charge modulo 3. The future application has core mass exponentially large after reserving B, so a virtual pile of size ≥2 exists. More generally this is an explicit additional hypothesis for the replacement lemma. Pointwise domination for nonnegative convex f is preserved by the removal. The virtual configuration c' together with the unchanged exterior has size ≥S_n and has at most two adjacent piles. Hence it stacks by the adjacent-purse theorem. Normalize its final count to 1, 2, or 3 by repeatedly replacing four co-located tokens with one using a neighboring site. Let its terminal site and count be r,k_f.

**Keep the exterior exactly.** Record the integer move counts in such a solution, and keep every move count on an edge not wholly inside I, including crossing edges. For core site i prescribe the signed demand
[
 d_i=k_f\mathbf 1_{i=r}+2\,\text{(kept moves out of i)}-\text{(kept moves into i)}.
]
Only a,b and possibly the internal site r have nonzero d_i. An internal demand is at most 3; negative demands are confined to a,b. Write d^+,d^- for the coordinatewise positive and negative parts. The internal part of the virtual flow balances c'+d^- against d^+: any exterior net imports are simply formal extra supplies at the two endpoints, the same in the actual flow replacement.

**Fractional endpoint deliveries.** For nonnegative λ,μ put
[
 f(i)=max{\lambda 2^{-(i-a)},\mu 2^{-(b-i)}}.
]
This is convex in i, nonnegative, and f of adjacent sites differ by a factor at most two (when not identically zero), so any internal pebbling move cannot increase its total potential. The balance equation for the virtual internal flow implies
[
 \lambda d_a^++\mu d_b^+
 le sum(c'_i+d_i^-) f(i)
 le sum(c^0_i+d_i^-) f(i).
]
The endpoint inequalities use f(a)≥λ, f(b)≥μ. These inequalities imply fractional simultaneous delivery of d_a^+,d_b^+ from c^0+d^- by simple direct routes within I. Indeed each source i with supply s_i can split it between the two endpoints, with yield per unit 2^{−(i−a)},2^{−(b−i)} respectively, and can freely leave any portion unused. The resulting attainable set is the Minkowski sum of compact downward-closed triangles with support function ∑s_i f(i) on nonnegative price vectors; separation gives the assertion. To see why nonnegative prices suffice, any separating vector may have its negative coordinates set to zero without changing its upper support value for a downward-closed set and without decreasing its value on a nonnegative goal.

Round each source's fractional delivered *output* to each endpoint down to an integer and use that many disjoint groups of exactly 2^distance input tokens to deliver them. Rounding loses <m tokens per endpoint; source capacities are respected. These are ordinary integral internal moves on the formal supply c^0+d^-. With the B-token reserve, deliver m more to each endpoint, the at-most-3 internal root demand (if present), and deg_I(i)+4 to every site. Total number of these additional output tokens is ≤2m+3+2(m−1)+4m≤8m+3, and each costs ≤2^(m−1) from the reserve vertex. The resulting internal marking y on the formal supply c+d^- satisfies y≥d^++deg_I+4 coordinatewise. The fictitious boundary imports do not have to arrive before these internal moves: at this stage we construct a move multiset with exact balances, and check legal order afterward.

**Exact integer finishing.** Add one prescribed move in each direction on every edge of I, costing deg_I(i) net at i. Put z_i=y_i−d_i^+−deg_I(i)≥4. Its alternating charge vanishes modulo 3. Indeed c'−d is balanced by virtual moves on a bipartite path, each of which changes the alternating charge by a multiple of three, and actual c has the same charge as c'. The braces have zero alternating charge. There exist b_e∈{0,1,2} for internal edges such that ∑_{e incident to i} b_e≡z_i modulo 3: solve recursively from a; the final endpoint constraint follows from the alternating sum. Add b_e more opposing pairs on e. What remains to be consumed at every site is a nonnegative multiple of 3, since at most four have been assigned there. Each such triple is the net cost of two moves to a neighbor and one back. These counts therefore give exact internal balances for d starting from actual c, together with unchanged exterior counts. The prescribed bracing connects all of I in both directions.

**Orderability lemma.** An integer move multiset with the exact required balances is legally orderable from an initial c to a nonempty pile at r if all vertices of its arcs are reachable from r in the reversed support. Necessity for actual solutions follows by pebble ancestry. For sufficiency reverse all moves, so each operation splits one token into two at the recorded adjacent vertex. Start with the final pile and take a longest legal sequence under the prescribed multiplicities. If unfinished, every source of a residual arc must now be empty. By nonnegative prescribed final balances every residual source has a residual predecessor (otherwise it must spend more than its present zero). A source strongly connected component among the residual sources is cyclic, every vertex in it lying on a directed cycle. It contains a site that previously held a token: either r is in it, or an edge entering it on an original reachable path must already have been used because no residual arc enters it. Insert a residual simple directed cycle at a time when this site held a token. Each split is legal and the cycle increases, rather than decreases, the marking at each of its vertices, so the rest of the old sequence is still legal. This contradicts maximality. Hence all reverse splits can be executed, and reversing order gives the desired pebbling solution. In the combined flow all original exterior arcs remain, and each original path segment through I may be replaced by a path of the new bidirectional braces. If r lies outside I, pick any original virtual pebble inside I and follow its descendant through each merge to the terminal pile. Its forward ancestry path must exit I on a used boundary arc; in reverse a path from r enters I via a kept arc, then reaches the whole core by bracing. If r lies in I, all brace vertices are reachable immediately. Thus the additional core arcs also meet the reachability condition. This proves the replacement lemma.

## 3. Applying the replacement

Assume a losing configuration of total at least S_n+ceil(4096·2^(n−R))+B+2, with R=⌊n/3⌋ and m=2R+1. Let I be the radius-R interval about its largest pile. Stabilize the exterior toward the nearest core endpoint until every exterior site has at most one pebble; break the midpoint tie arbitrarily and use only inward moves. Each move lowers the exterior total by at least one, so the loss in overall size is at most the initial exterior total <4096·2^(n−R). Do not spend any core pebbles. The new total is ≥S_n+B+2. Moreover P>2^n/16 and B=(8m+3)2^(2R)=o(2^n), so the reserve and a large remaining core are available for all sufficiently large n. The replacement lemma stacks this configuration, contradicting that it was losing. This proves the announced upper bound. No bound on multiplicities or location is imposed on the original configuration. The threshold lower bound is the earlier obstructing example.
