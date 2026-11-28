# The Fejes Tóth sausage conjecture

Let \(C\) be a nonempty finite set with pairwise distances at least 2 in \(\mathbb R^d\), \(d\ge5\), and \(K=\operatorname{conv} C\). If \(B^d\) is the unit ball and \(\kappa_j=\operatorname{vol}(B^j)\), then
\[
\operatorname{vol}_d(K+B^d)\ \ge\ \kappa_d+2(|C|-1)\kappa_{d-1}.
\]
The right side is attained by a line of touching balls. This proof uses the exact rational checks in the companion `certify.py`; `root_scalar_cert.py` gives independent checks in dimensions 5 through 41.

## Local inequality

Fix a center at the origin, write the other centers as \(2b_i e_i\) with unit \(e_i\) and \(b_i\ge1\), and let \(V\) be the origin's Voronoi cell. At a unit direction \(u\) put
\[
s=\max(0,\max_i u\cdot e_i),\qquad t=\max(0,\max_i (u\cdot e_i)/b_i).
\]
For a direction attaining \(s>0\), up to the Voronoi boundary at \(1/t\), the projection of \(ru\) onto that direction lies in the first half of \([0,2b_i e_i]\). Therefore the radius of \(V\cap(K+B^d)\) is at least \(\min(t^{-1},(1-s^2)^{-1/2})\); if \(s=0\) the ball itself suffices. Use the usual infinite reciprocals. Set \(T=2\kappa_{d-1}/\kappa_d,\ M=2^{d/2}\), and let \(\psi(s)=\min\{M,(1-s^2)^{-d/2}\}\), \(L(t)=(M-t^{-d})_+\). The radial lower bound to power \(d\) is at least \(\psi(s)-L(t)\), by \(\min(A,B)\ge\min(A,M)-(M-B)_+\).

It suffices to show
\[
\int_{\mathbb S^{d-1}}\big[\psi(s)-1-L(t)-(T-1)\mathbf1_{\{s>0\}}\big]\,du\ \ge\ 0. \tag{1}
\]
Indeed it implies a local volume bound \(\kappa_d\alpha+2\kappa_{d-1}(1-\alpha)\), where \(\alpha\) is the solid-angle fraction of \(s=0\). Across centers these fractions sum to one (an almost-everywhere unique maximizer of \(u\cdot c\)); the Voronoi cells partition up to null sets.

## Distant-site deletion

Sites \(b_i\ge\sqrt2\) never change \(L\). Adding any such site does not decrease (1). To see this, let \(\Delta_r\) be the added area when its radius-\(r\) angular cap is added to old caps of that radius. Write \(A(\theta)=\int_0^\theta\sin^{d-2}t\,dt\). Radially compress the new hemisphere about its direction via \(A(\theta')=A(\theta)A(r)/A(\pi/2)\), leaving azimuth fixed. Area scales by \(A(r)/A(\pi/2)\). The displacement \(\theta-\theta'\le\pi/2-r\) follows from log-concavity of \(A\): \(A(\theta-h)/A(\theta)\) increases with \(\theta\) for \(h=\pi/2-r\). Log-concavity follows by noting that \(g=\sin^{d-2}\) is log-concave, so \(A/g=\int_0^\infty g(\theta-z)/g(\theta)\,dz\) is nondecreasing, extending \(g\) by zero below zero. Under compression, any newly covered hemisphere direction stays outside the old open radius-\(r\) caps by the triangle inequality. Hence \(\Delta_r\ge[A(r)/A(\pi/2)]\Delta_{\pi/2}\).

Integrate this bound over the superlevels of \(\psi\). The area-normalized hemisphere average of \(\psi-1\) in the single-site case is at least \(T-1\), because when \(b=1\) the radial function to power \(d\) of the half-cylinder \([0,1]\times B^{d-1}\) is exactly \(\psi(s)-L(s)\), with hemisphere average \(T\). This proves deletion. In particular \(1<T<M\).

## Facet calculation

Use the Voronoi polyhedron of the remaining centers, \(1\le b_i<\sqrt2\). On a facet \(F\) in \(x=b_i e_i+y\), \(y\perp e_i\), put \(b=b_i,\ R=|x|,\ q=|y|\). In the corresponding angular region \(t=1/R,\ s\ge b/R\), and the angular Jacobian is \(bR^{-d}\). By monotonicity of \(\psi\), the angular integral on this region is at least \(b\int_F f_0(x)\,dx\), where
\[
f_0(x)=\min\{\max(1,q)^{-d},\,MR^{-d}\}-TR^{-d}. \tag{2}
\]
For \(R\le\sqrt2\), the formula reduces to \(1-TR^{-d}\): here \(b/R\ge1/\sqrt2\) and \(q\le1\). For \(R\ge\sqrt2\) use \(L=0\) and \(\psi(b/R)=\min(M,(R/q)^d)\). The integral of (2) over the entire hyperplane is nonnegative. In hemisphere coordinates it integrates, up to the positive factor \(b\), to \(\psi(s_i)-L(s_i/b)-T\) with \(s_i=u\cdot e_i\), which dominates \(\psi(s_i)-L(s_i)-T\), of integral zero. The sign of (2) as \(R\) increases is minus, plus, minus, with empty phases allowed: below \(\sqrt2\) it is increasing, in the capped upper region it is \((M-T)R^{-d}\), and subsequently the sign is that of the decreasing \((1+b^2/q^2)^{d/2}-T\). Absolute integrability on the hyperplane follows from the \(O(R^{-d})\) tail.

The foot \(b_i e_i\) lies in \(F\), indeed in its relative interior: pairwise separation gives \(b_i(e_i\cdot e_j)\le(b_i^2+b_j^2-1)/(2b_j)<b_j\). For a codimension-\(j\) face \(P_j\) let \(h_j\) be its affine-hull foot, \(\rho_j=|h_j|\). Its affine hull is equidistant from 0 and at least \(j\) distinct retained sites. The centroid identity for \(j+1\) points differing pairwise by at least 2 gives
\[
\rho_j^2\ge r_j^2:=2j/(j+1).
\]
More generally if some point on that face has norm below \(r_{j+1}\), its foot belongs to the face: otherwise along the segment from the foot to that point an extra site equality is hit, with \(j+2\) distinct sites equidistant at a norm still below \(r_{j+1}\). The centroid identity contradicts this.

## Three divergences

Along each chain of faces beginning at a facet define \(f_j=(d-j)\int_0^1 v^{d-j-1} f_{j-1}(h_j+v(x-h_j))\,dv\), for \(j=1,2,3\), treating each preceding function as radial on the corresponding affine subspace. Then \((x-h_j)f_j/(d-j)\) has divergence \(f_{j-1}\) there. The required signs are
\[
 f_1\ge0\quad(R\ge r_3),\qquad
 f_2\ge0\quad(R\ge r_4),\qquad
 f_3\ge0\quad(R\ge r_4).
\]
Once the first primitive becomes nonnegative, it stays so: its numerator is a radial cumulative integral of (2), with the three sign phases above and a nonnegative limit. The second and third cumulative integrals each integrate a function with at most one minus-to-plus change, so persistence also holds. For \(j=2,3\), if the anchor is larger than its test radius the preceding integrand is already nonnegative throughout the domain. For \(j=1\) and \(b>r_3\), \(T<r_3^d\) (from the first scalar test below) gives \(f_0(b)>0\) at the anchor. Then the positive-to-negative tail of \(f_0\), together with its nonnegative full radial integral, gives positivity of \(f_1\) at every finite radius in its domain.

For the tests themselves (\(R^2=3/2,8/5,8/5\) respectively), every inner radius is below \(\sqrt2\). The innermost integrand is \(1-TR^{-d}\), increasing in \(R\). Nested squared radii are convex combinations of all ancestor squared anchors and squared test radius, so minimize all anchors at \(r_j^2\). With independent \(U_i\) of density \((d-i)u^{d-i-1}\), the three resulting innermost squared radii are
\[
X_1=1+\tfrac12 U_1^2,\quad
X_2=1+U_1^2(\tfrac13+\tfrac4{15}U_2^2),\quad
X_3=1+U_1^2(\tfrac13+U_2^2(\tfrac16+\tfrac1{10}U_3^2)).
\]
The companion exact computation verifies \(1-T\mathbb E X_i^{-d/2}>0\) for \(d=5,\ldots,11\), using the upper Taylor section of even order 40 for \((1+x)^{-d/2}\), rational monomial moments, and \(\pi>3\) in even dimensions. For each parity these bounds propagate from \(d\ge10\). Condition on \(U_2,U_3\), write \(X=1+w U_1^2\) (\(w\ge1/3\)). Substitution \(v=u/\sqrt{1+wu^2}\) gives
\[
g_d(w):=\mathbb E_{U_1}(1+wU_1^2)^{-d/2}
=(d-1)(1+w)^{-(d-1)/2}\int_0^1 z^{d-2}(1-\tfrac{w}{1+w}z^2)^{-1/2}\,dz .
\]
Hence \(g_{d+2}(w)/g_d(w)\le(d+1)/((d-1)(1+w))\). Multiplying by \(T_{d+2}/T_d=(d+2)/(d+1)\) gives at most 1 when \(d\ge10\). The other \(U_i\) are stochastically increasing with \(d\), and increasing them only decreases \(g_d(w)\). Thus the exact tests hold in every dimension.

For the divergence theorem truncate all faces by the same origin-centered ball of radius \(\Lambda>r_4\). When a foot lies in a face, the spherical boundary flux is nonnegative by the primitive sign; on each flat subfacet the flux is a nonnegative constant times the integral of the primitive there. Codimension-4 integrands \(f_3\) are nonnegative by the radius bound. At codimension 2 or 3, either the integrand is nonnegative throughout or there is a negative point below the next radius threshold, and the foot belongs to the face by the previous lemma, so divergence applies. At the original codimension-1 facet the foot is always inside. Working back up proves nonnegative \(\int_{F\cap B_\Lambda} f_0\) in every facet. The continuous radial fields admit divergence on the truncated polyhedra; at their centers this follows directly from continuity and the radial averaging formula. Absolute integrability of (2) now lets \(\Lambda\to\infty\). This proves (1) and the claimed inequality. □

## Equality

The same argument gives uniqueness up to rigid motion. Continue excluding \(b_i=\sqrt2\) in the retained sites. On every retained facet the top foot is strictly inside the facet, so its flat flux coefficient at any genuine boundary face is positive. In codimension 2 or 3, the integral of the previous primitive over each nonempty face of its stated relative dimension is strictly positive. Here are details of strictness. If that integrand is nonnegative on the face, it is positive on a relatively open subset: each radial primitive has no interval of zero values (otherwise its cumulative integral would be constant zero there, forcing the preceding radial function to vanish on an interval, which (2) does not). All these faces have positive dimension, so norms vary on every relatively open subset. Otherwise the foot is inside the face. If any bounding facet in its affine span does not contain the foot then the flux there is strictly positive by induction on codimension, starting with strict positivity of \(f_3\) in codimension 4. Contributions from all other boundaries are nonnegative. If every bounding facet passes through the foot, the face is a full-dimensional cone from the foot (including the case of the entire affine plane). Its radial integral is its positive angular fraction times the full-plane integral. The latter is strictly positive: for \(j=2,3\) the cumulative radial integral is strictly positive at or beyond the test radius and is then nondecreasing, because its integrand \(f_{j-1}\) is nonnegative at large radii. These primitive functions are absolutely integrable where used: (2) is \(O(R^{-d})\), and successive radial integrals give \(f_j=O(R^{-(d-j)})\) in the plane of dimension \(d-j\); the next face has dimension \(d-j-1\). Thus truncated positive flat contributions persist in the limit.

It follows that a proper top facet (one with boundary in its affine span) makes the local inequality strict. A top facet equal to its entire hyperplane makes it strict if \(b_i>1\), since \(\psi(s_i)-L(s_i/b_i)-T>\psi(s_i)-L(s_i)-T\) for a positive-area subset. Therefore at equality every retained Voronoi cell, if it has any facets, has only whole-hyperplane facets at distance 1 from its center. Those hyperplanes must be parallel; and any nonparallel retained constraint would cut one of the entire hyperplanes, so all retained centers seen from that center are collinear and any nearest center in an occupied direction is at distance 2.

If there is more than one center, equality also requires each center to have at least one retained neighbor. In fact the first distant direction added to an empty list gives a strict increase in (1): the hemisphere average \(\psi-T\) is strictly positive, since its average equals the average of \(L(s)\) in the contact calculation and that quantity is positive on a set of positive area. More generally adding a distant direction to an existing set has strict positive gain whenever it adds positive hemisphere area, by the same estimate.

Thus at equality the graph joining centers at distance 2 has no isolated vertices, and at each vertex its at most two contact edges lie on a common line in opposite directions. Each nontrivial component is a finite straight chain: along a path successive edges are collinear, and no cycle is possible for a finite line with edges of fixed length 2. Pick an endpoint \(c\) of one such chain. At \(c\) only one retained direction is possible, since two opposite directions would each have a nearest contact (and there cannot be more than one retained site in either direction by separation). Any other different direction must be at least \(2\sqrt2\) away and, when added first after the single retained direction, adds positive hemisphere area, contradicting equality. Hence all centers lie on that ray and are collinear. Their rounded hull volume on a line depends only on the span, and the span is \(2(|C|-1)\) only if every successive gap is exactly 2. This proves the equality characterization.
