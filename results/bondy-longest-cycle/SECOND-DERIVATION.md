# Bondy's minimum-degree longest-cycle conjecture

## Statement and outside-circumference input

Let \(G\) be a finite simple \(k\)-connected graph of order \(n\)
and minimum degree \(\delta\), and assume
\[
 (k+1)\delta\ge n+k(k-1).
\]
The claim is that for every longest cycle \(C\) of \(G\), no
component of \(G-V(C)\) contains a path on \(k\) vertices.

Use the established cycle-domination theorem under the same
hypotheses: if \(C\) is a longest cycle, then the circumference
of \(G-V(C)\) is at most
\[
 \min\{k-1,\delta-k\}.
\]
This is Theorem C in Nikoghosyan, arXiv:2305.02332v2, p. 3,
where the established 2009 theorem is cited. Only the \(k-1\)
upper bound is used below. The cases \(k\le2\) are established
cases of the conjecture, so assume \(k\ge3\).

Fix an arbitrary longest cycle \(C\), and suppose some component
\(H\) of \(G-V(C)\) contains a path on \(k\) vertices. Let
\(P=x_1,\ldots,x_p\) be a longest path of \(H\), where \(p\)
counts vertices, so \(p\ge k\). Set
\[
 b=k-1,\qquad h=|V(H)|,\qquad t=h-p,\qquad q=\delta-k+1.
\]
All cycles of \(H\) have length at most \(b\), and \(q\ge1\)
since \(G\) is \(k\)-connected. The upper bound on \(n\) is
\[
 n\le(k+1)q+k-1.
\]

## 1. A degree bound for a maximal rooted spreading

Choose vertex-disjoint paths \(L_1,\ldots,L_p\) in \(H\),
where \(L_i\) starts at \(x_i\) and ends at \(w_i\).
Trivial paths are allowed. First maximize the total number
of vertices covered by these paths, then minimize
\(\sum_{i=1}^p d_H(w_i)\) subject to that maximum. Call a
path advanced if it has positive edge length.

Every neighbor of any \(w_i\) lies on one of the \(L_j\):
otherwise that neighbor could be appended to \(L_i\).
Each \(L_i\) contains exactly one vertex of \(P\), namely
its root \(x_i\), because all roots occur on their respective
paths and the paths are vertex-disjoint.

Consider an advanced \(L_i\). If \(w_i\) has any neighbor
on another path \(L_j\), form the following arms from \(w_i\)
to distinct roots of \(P\). Its own arm to \(x_i\) is the
reverse of \(L_i\). For each \(j\ne i\) with a neighbor on
\(L_j\), take the edge to the neighbor farthest from \(x_j\)
along \(L_j\), followed by that prefix of \(L_j\) in reverse.
Write \(a_j\) for the edge length of each chosen arm.
For its own arm this is at least the number of neighbors
on \(L_i\), since all those neighbors precede the endpoint.
On another arm, the deepest neighbor has depth at least
\(s-1\) when there are \(s\) such neighbors, and the entering
edge contributes one, so \(a_j\ge s\).

The arms are disjoint except at \(w_i\) and avoid \(P\) except
at their distinct roots. For two chosen roots \(x_j,x_\ell\)
with \(j<\ell\), the two arms give a path of edge length
\(a_j+a_\ell\) between the roots. Replacing the corresponding
segment of \(P\) by that path must not extend \(P\); joining
it with the segment instead gives a simple cycle of \(H\).
Thus
\[
 a_j+a_\ell\le \ell-j,\qquad
 (\ell-j)+a_j+a_\ell\le b.
\]
Sum the first inequality over consecutive chosen roots, and
apply the second to the first and last roots. It follows that
\(2\sum_j a_j\le b\), and in particular
\[
 d_H(w_i)\le \lfloor b/2\rfloor.
\]
If \(w_i\) has no neighbor on another leg, its degree is at
most the length \(|E(L_i)|\) of its own leg. It is also at
most \(b-1\): with at least two neighbors, the chord to its
earliest neighbor on the leg and the intervening leg segment
form a cycle of order at least \(d_H(w_i)+1\); with just
one neighbor the bound holds since \(b\ge2\). Thus every
advanced endpoint has degree at most \(b-1\).

Now let \(w_i=x_i\) be a trivial endpoint with \(d_H(x_i)>b-1\).
It cannot be adjacent to a vertex at depth at least two
on another leg \(L_j=x_j,y_1,\ldots,y_s\). If adjacent to
\(y_\ell\) for \(\ell\ge2\), transfer the suffix
\(y_\ell,\ldots,y_s\) to the path starting at \(x_i\), via
the edge \(x_i y_\ell\), and end the remaining prefix of
\(L_j\) at \(y_{\ell-1}\). Those are vertex-disjoint replacements,
with exactly the same total covered set. The endpoint \(y_s\)
is unchanged in the endpoint set; the sole endpoint substitution
is \(x_i\) by \(y_{\ell-1}\). The latter is an advanced
endpoint in a maximum-coverage spreading, hence has degree
at most \(b-1\) by the preceding argument. This strictly
improves the secondary optimum, a contradiction.

Consequently all off-\(P\) neighbors of any such high trivial
endpoint are first vertices of advanced paths. Each first
vertex has at most \(\lfloor b/2\rfloor\) neighbors on \(P\),
including its own root. In fact, the indices of any two
of these neighbors must differ by at least two (otherwise
inserting the first vertex into \(P\) makes a longer path)
and by at most \(b-2\) (the segment of \(P\) and these two
edges make a cycle). The largest possible size of such
an index set is \(\lfloor b/2\rfloor\); the bound is also
valid when there is only one neighbor.

Charge the off-\(P\) incidences of the high trivial endpoints
to the advanced legs at those first vertices. Each advanced
leg receives at most \(\lfloor b/2\rfloor-1\) charges. If its
endpoint has a neighbor on another leg, endpoint degree plus
these charges is at most \(2\lfloor b/2\rfloor-1\le b-1\).
Otherwise endpoint degree plus charges is at most
\(|E(L_j)|+b-1\), using its own-leg degree bound. In either
case use the latter, weaker bound.

For trivial endpoints of degree at most \(b-1\), charge
only the baseline \(b-1\). For every other trivial endpoint
\(x_i\), its degree is its degree in \(H[V(P)]\) plus the
off-\(P\) incidences already charged, and its first term is
at most \(b-1+(d_{H[V(P)]}(x_i)-b+1)_+\), with \(r_+=\max(r,0)\).
Finally, the sum of the advanced leg lengths is at most
the number \(t\) of off-\(P\) vertices of \(H\). We have proved
\[
 \sum_i d_H(w_i)\le
 (b-1)p+t+\sum_i(d_{H[V(P)]}(x_i)-b+1)_+ . \tag{1}
\]

## 2. Bounding the positive excess by shifted intervals

The endpoints \(x_1,x_p\) of \(P\) have no neighbors outside
\(P\), since \(P\) is longest. Each has at most \(b-1\)
neighbors in \(H\): an edge from the endpoint past the first
\(b\) path vertices (in its direction) would close a cycle
of length at least \(b+1\). Here \(b\ge2\), so an edge past
the first \(b\) vertices is not the initial path edge.

Let \(e_i=(d_{H[V(P)]}(x_i)-b+1)_+\). For any \(i\) with
\(e_i>0\), \(x_i\) is an internal vertex of \(P\). Define
\(\ell_i,r_i\) to be the minimum and maximum indices of its
neighbors on \(P\). They lie to opposite sides of \(i\),
and
\[
 i-\ell_i\le b-1,\qquad r_i-i\le b-1
\]
by the cycle formed with a chord (and these bounds also
hold for adjacent path neighbors). Define the integer interval
\[
 I_i=[\,i+\ell_i,\ i+r_i-b\,].
\]
It has at least \(e_i\) elements, since
\(d_{H[V(P)]}(x_i)\le r_i-\ell_i\).

The intervals are strictly ordered and disjoint. If \(i<j\)
and \(r_i\le j\), then
\[
 \max I_i\le i+j-b<2j-b+1\le\min I_j.
\]
If \(\ell_j\ge i\), then
\[
 \max I_i\le2i-1<i+j\le\min I_j.
\]
The remaining case is \(r_i>j\) and \(\ell_j<i\).
The two disjoint path segments \(x_{\ell_j},\ldots,x_i\)
and \(x_j,\ldots,x_{r_i}\), joined by the two extremal
neighbor edges \(x_{\ell_j}x_j\) and \(x_i x_{r_i}\),
give a simple cycle of length
\(i+r_i-j-\ell_j+2\). This is at most \(b\), so
\(\max I_i=i+r_i-b\le j+\ell_j-2<\min I_j\).
The weak-inequality cases above explicitly include equality
with the other interval's root.

All \(I_i\) lie in the integer range
\([2,2p-b-1]\) because \(2\le i\le p-1\),
\(\ell_i\ge1\), and \(r_i\le p\). Thus no restriction to
indices of actual vertices is required: positions beyond
\(p\), where present, are included in the count. Their total
size is at most \(2p-b-2\), so (1) gives
\[
 \sum_i d_H(w_i)\le (b-1)p+t+(2p-b-2)
                 = kp+t-k-1. \tag{2}
\]

## 3. Attachment spacing on the fixed longest cycle

For each \(i\) let \(Z_i=N_G(w_i)\cap V(C)\), and put
\(Z=\bigcup_i Z_i\), \(m=|Z|\). Because \(H\) is a component
of \(G-V(C)\), all neighbors outside \(H\) of a vertex of
\(H\) lie on \(C\). The root \(x_1\) must have a trivial leg:
it has no neighbor outside \(P\). By its degree bound in
\(H\), it therefore contributes
\[
 m\ge |Z_1|\ge\delta-(k-2)=q+1\ge2 .
\]

For clarity, the usual spreading attachment bound
\(|C|\ge m+\sum_i|Z_i|\) follows directly here. Label each
\(z\in Z\) by the nonempty set \(A_z=\{i:z\in Z_i\}\).
For consecutive sites \(z,z'\) in the cyclic order of \(Z\)
and distinct labels \(i\in A_z,j\in A_{z'}\), traverse from
\(z\) to \(w_i\), along \(L_i\) backwards to \(x_i\), along
the segment of \(P\) to \(x_j\), then along \(L_j\) to
\(w_j\) and onto \(z'\). This is a simple path with all
internal vertices outside \(C\), of edge length at least
\(|i-j|+2\). If \(i=j\), the path \(z,w_i,z'\) instead has
length two. Replacing the specified rim gap with any of
these paths produces a cycle, so the gap length is at least
\(2+\max_{i\in A_z,j\in A_{z'}}|i-j|\).

Let \(s_z=\max A_z-\min A_z\). For two nonempty sets of
integers \(A_z,A_{z'}\), the maximum cross distance is at
least \((s_z+s_{z'})/2\): take the two extreme cross
differences whose sum is \(s_z+s_{z'}\). Summing the gap
bounds and using \(s_z\ge |A_z|-1\) proves
\[
 |C|\ge2m+\sum_{z\in Z}s_z
      \ge m+\sum_{z\in Z}|A_z|
      =m+\sum_{i=1}^p|Z_i|. \tag{3}
\]
This argument also works when \(m=2\), taking both directed
gaps along the same rim between the two sites.

Now (2) and (3) give
\[
 \begin{aligned}
 |C|&\ge q+1+p\delta-\sum_i d_H(w_i)\\
     &\ge q+1+p(\delta-k)-t+k+1.
 \end{aligned}
\]
Adding \(h=p+t\) off-rim vertices yields
\[
 n\ge |C|+h\ge (p+1)q+k+2
 \ge(k+1)q+k+2.
\]
This contradicts \(n\le(k+1)q+k-1\).
Since \(C\) was arbitrary, the required conclusion holds for
every longest cycle. The proof needs only the stated established
outside-cycle domination theorem, not any path version of Bondy's
conjecture.
