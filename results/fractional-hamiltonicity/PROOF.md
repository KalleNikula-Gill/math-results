# A proof of the Scheinerman–Ullman fractional Hamiltonicity conjecture

We prove that every 2-tough finite simple graph on at least three vertices is fractionally Hamiltonian. The central step is an induction for 2-tough proximity graphs of weighted trees. The last induction case does not discard an expensive three-mark twig. Instead, delete only a simplicial mark and re-embed the other two marks on a longer common stem replacement, keeping all remaining graph-edge distance bounds.

## 1. The tree inequality

**Theorem.** Let a finite metric tree T be the union of paths between n>=3 marked points, where distinct marks may occupy the same point. Suppose a 2-tough graph G on the marks has d_T(v,w)<=1 for every edge vw. Then the total length L(T) is at most n/2.

A connected graph is 2-tough if for every deletion set S that leaves at least two nonempty connected components, |S| is at least twice their number. Adding edges preserves 2-toughness. We may therefore replace G by the unit proximity graph H on the marks: an edge joins every pair of distinct marks of distance at most 1. Below we write G for that graph. In applications of induction, only the upper bound on graph-edge distances is required; nonedges need not be specified.

### 1.1 Depth order and 2-tough deletion

Choose an arbitrary point o of T as root. Let x be a mark of maximum depth D_x=d(o,x). The following elementary dominance is important:

> If y,z are neighbors of x and D_y<=D_z, then N[z]⊆N[y], where brackets denote closed neighborhoods.

Indeed for any mark v let h_v be the depth of its projection onto the root–x path. For w∈N[z], first suppose h_w>=min(h_y,h_z). The lowest common ancestor of y and w has depth at least min(h_y,h_z), so
d(y,w)<=D_y+D_w−2 min(h_y,h_z).
If the minimum is h_y, this is at most D_y+D_x−2h_y=d(y,x)<=1. If the minimum is h_z, use D_y<=D_z to bound it by D_z+D_x−2h_z=d(z,x)<=1. Otherwise h_w<min(h_y,h_z), and the lowest common ancestor of w with either of y,z is at depth h_w, so d(y,w)<=d(z,w)<=1. This proves dominance. In particular, the neighbors of x form a clique, so x is simplicial.

Let Y be any set of at most two of x's deepest neighbors, choosing them as a bottom segment of the closed-neighborhood inclusion order (ties do not matter). The graph
G' = G−({x}∪Y)
is 2-tough whenever nonempty. To prove it, suppose G'−S has c>=2 components and |S|<2c. If some neighbor z of x survives in G'−S, z dominates every y∈Y by the preceding inclusion, and its closed neighborhood also contains N[x] since x is simplicial. Restoring x and Y can only attach those vertices to z's component, joining no other component; every restored vertex is adjacent to z. Hence G−S still has c components, which contradicts |S|<2c. If no neighbor of x survives, restore x alone to obtain G−(S∪Y). Then x is isolated, so there are c+1 components with at most |S|+2<=2c+1 vertices deleted, again a contradiction. This also covers Y empty.

### 1.2 Induction with a two-mark re-embedding

We induct on n. If G is complete, all mark distances are at most 1. The midpoint of a diametral path is at distance at most 1/2 from every mark (in a tree every point's distance to this midpoint is at most half the diameter, as follows by projection onto the diameter). The union of paths from the midpoint to the marks contains T; hence L(T) is at most their total length, at most n/2.

Otherwise the 2-tough graph has minimum degree at least four: for any nonuniversal vertex v, deleting its neighbors isolates v from at least one other mark, requiring at least four deletions, while universal vertices have degree at least as high. Thus n>=6. The deletion graphs below have at least three vertices. A hull of an arbitrary surviving set always means the minimal subtree spanning it; retain all original distances between its marks.

Choose the deepest mark x, its deepest neighbor y, and its second deepest neighbor z as above. If deleting x from the hull costs at most 1/2 length, apply induction to the hull without x, using safe deletion with Y empty.

Suppose this single-mark loss is greater than 1/2. If deleting x,y jointly costs at most 1, use induction and safe pair deletion. Otherwise let T_0 be the hull of all marks other than x,y. The joint lost region must be a single twig with two arms from a common branch point p to x and y, attached to T_0 at w. To see this, if one mark were in T_0, or the two lost branches were separate, the sum of their pendant branches would be at most d(x,y)<=1. In the contrary case the hull adds just the stem w–p and the two arms; this includes a degenerate arm if one mark lies on the stem to the other, which the estimates below will exclude.

Write
alpha=d(p,x), beta=d(p,y), gamma=d(w,p).
With y still present, the length lost by deleting x alone is alpha, so alpha>1/2. The edge xy gives alpha+beta<=1, hence beta<1/2. Since at least one outside neighbor of x is in T_0, alpha+gamma<=1. In particular beta>0 (otherwise joint loss at most 1) and gamma>0 (otherwise joint loss at most d(x,y)). Set delta=1−alpha−gamma. Every neighbor of x other than y lies in T_0 within distance delta of w, since its path from x passes through w. In particular z does.

Let T_1 be the hull of the remaining marks after also deleting z. If w still lies in T_1, the additional loss from deleting z is at most d(w,z)<=delta, and total loss for x,y,z is at most alpha+beta+gamma+delta=1+beta<3/2. Safe triple deletion and induction finish. Even if w does not lie in T_1, use safe triple deletion whenever the total loss is at most 3/2.

It remains to handle w outside T_1 and excessive triple loss. Because T_0 is the hull obtained by adding just z to T_1, the removed part of T_0 is the segment from its attachment u in T_1 to z, and w lies on it. Write a=d(u,w), b=d(w,z). A further neighbor of x distinct from y,z lies in T_1 by the minimum-degree bound, so alpha+gamma+a<=1, giving a<=delta. Also alpha+gamma+b<=1 from edge xz, giving b<=delta. The entire lost length outside T_1 is
C=a+gamma+alpha+beta+b > 3/2.
The distances from u to y,z are
d_y=a+gamma+beta,  d_z=a+b.
Both are at most 1: for y use beta<alpha and a+gamma+alpha<=1; for z use a+b<=2delta<1. Also beta<=1−alpha and gamma+b<=1−alpha, so C<=2−alpha+a. Thus C>3/2 implies alpha−a<1/2, and hence
d_y+d_z = C−(alpha−a) > 1.

**Now delete only x.** Rebuild the positions of y,z relative to T_1 as follows: attach to u a common stem of length
s=(d_y+d_z−1)/2,
and at its end two arms of lengths d_y−s and d_z−s, terminating in y,z respectively. These lengths are nonnegative since both depths are at most 1 and their sum exceeds 1. All distances from y or z to marks of T_1 remain exactly as before, as their paths pass through u and their distances to u have been preserved. The distance between y and z is now exactly 1. They were adjacent because both are neighbors of the simplicial x; in any case every required edge distance in G−x remains at most 1. The length of the two-mark replacement is (d_y+d_z+1)/2. The total loss relative to the old tree is
C − (d_y+d_z+1)/2
= alpha + (gamma+beta+b−1)/2
<= 1/2,
using the sum of alpha+beta<=1 and alpha+gamma+b<=1.

The proximity graph on the re-embedded marks contains G−x, which is 2-tough by the deletion lemma. Thus induction applies on n−1 marks to this new tree, and gives L(T)<= (n−1)/2 + 1/2 = n/2. All cases are complete.

## 2. The laminar LP implication

Let G now be any 2-tough graph of order n>=3. Optimize
minimize Σ_{e∈E(G)} x_e,
subject to x_e>=0 and x(delta(S))>=2 for every nonempty proper S⊂V(G).
The graph is connected, so the LP is feasible, and the singleton inequalities give Σ_e x_e>=n.

The dual has nonnegative y_S and objective maximize 2Σ_S y_S, with Σ_{S:e∈delta(S)} y_S<=1 on every graph edge. Use only cut sets not containing a fixed root vertex (opposite cut sides have identical edge vectors). A dual optimum exists in a compact set since every such nontrivial cut crosses at least one graph edge and hence every y_S<=1. Among optima choose one maximizing Σ_S y_S |S|². If two positive sets A,B overlap without containment, move min(y_A,y_B) from both to A∩B and A∪B. Both remain nontrivial proper cut sets avoiding the fixed root. Coordinatewise cut submodularity keeps edge loads at most 1, and the primary objective is unchanged. The secondary objective increases by 2 min(y_A,y_B)|A\B||B\A|>0, contradiction. Thus the positive sets are laminar.

Make a weighted containment tree from that laminar family plus V(G) as root. The edge entering S from its least containing tree node has length y_S. Place each graph vertex's mark at its least containing tree node (the root if no laminar set contains it). This tree is the hull of the marks: each tree edge separates exactly the nonempty proper S from its complement, contains a mark on each side, and therefore lies on some mark-to-mark path. For any graph edge uv, the distance between its marks is exactly the sum of y_S over cuts separating u and v, at most 1. Section 1 therefore bounds Σ_S y_S=L(T)<=n/2. LP duality gives primal optimum at most n, hence exactly n. Every singleton degree constraint equals 2 at an optimum, since their sum is exactly 2n. For an edge uv, the two-vertex cut constraint gives 4−2x_uv>=2, hence x_uv<=1. This optimum is a fractional Hamiltonian solution with all the asserted conditions.
