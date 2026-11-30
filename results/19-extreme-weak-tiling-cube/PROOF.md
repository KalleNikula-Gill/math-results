# A fractional extreme weak tiling measure for the unit cube

**Theorem.** The three-dimensional cube \(K=[0,1]^3\) has a weak complement tiling measure which is an extreme point of the set of all weak complement tiling measures of \(K\), but is not a proper tiling measure. This answers [Kolountzakis–Lev–Matolcsi, Problem 7.3](https://arxiv.org/html/2209.04540v3#S7.SS3) in the negative.

The example is periodic, but the proof of extremality permits arbitrary nonperiodic decompositions.

## 1. The fractional covering

Coordinates below are half-grid coordinates: the triple \(t\in\mathbb Z^3\) places \(K\) at the point \(t/2\). Let the weight \(w(t)\) be periodic modulo 4. It is 1 at the residue 000, 1/2 at the following fourteen residues, and zero elsewhere:
~~~
012  021  023  032  102  120  200
211  213  222  231  233  302  320
~~~
For example, 012 denotes \((0,1,2)\). Define
\[
\mu=\sum_{t\in\mathbb Z^3}w(t)\delta_{t/2},\qquad \nu=\mu-\delta_0.
\]
The measure \(\nu\) is positive and locally finite. An interior half-grid cell with lower corner \(c/2\) is covered exactly by shifts \(t=c-b\) with \(b\in\{0,1\}^3\). The covering sum is 1 at every cell. This finite calculation follows by putting \(2w(000)=2\) and \(2w=1\) on the fourteen listed residues: for each \(x,y,z\in\{0,1,2,3\}\), add
\[
2w(x,y,z)+2w(x-1,y,z)+2w(x,y-1,z)+2w(x,y,z-1)
+2w(x-1,y-1,z)+2w(x-1,y,z-1)+2w(x,y-1,z-1)+2w(x-1,y-1,z-1),
\]
reducing all arguments modulo 4. Every entry is 2; eight are contributed by the unit-weight residue alone and the other 56 by two distinct half-weight residues. The integer-only replay included with the proof verifies all 64 entries. Boundary planes have measure zero. Hence
\[
\mathbf 1_K*\mu=1 \quad\text{a.e.},\qquad
\mathbf 1_K*\nu=1-\mathbf 1_K=\mathbf 1_{K^{\mathsf c}}\quad\text{a.e.}
\]

## 2. Every covering weight on this support is forced

Let \(S_1=4\mathbb Z^3\) denote the unit-weight starts in integer half-grid coordinates, let \(S_{1/2}\) denote the half-weight starts, and put \(S=S_1\cup S_{1/2}\). Consider any positive locally finite \(\widetilde\mu\) supported on \(S/2\) with \(\mathbf 1_K*\widetilde\mu=1\) a.e. It is atomic since the supporting grid is discrete, but its weights need not initially be periodic.

Each half-grid cell has either a unique admissible start in \(S_1\), or exactly two in \(S_{1/2}\), by the covering calculation. Hence all \(S_1\) masses are forced to 1. Join two starts of \(S_{1/2}\) if they are the two admissible starts of a half-grid cell. Along any such edge \(uv\) we have
\[
\widetilde\mu(\{u/2\})+\widetilde\mu(\{v/2\})=1.
\]
Here is a literal odd cycle, without reducing the coordinates modulo 4. The third column gives the cell whose two admissible starts are the first two columns.
~~~
start               next start          cell
(-4,-2,-3)          (-4,-3,-2)          (-4,-2,-2)
(-4,-3,-2)          (-5,-4,-2)          (-4,-3,-2)
(-5,-4,-2)          (-4,-5,-2)          (-4,-4,-2)
(-4,-5,-2)          (-3,-4,-2)          (-3,-4,-2)
(-3,-4,-2)          (-2,-3,-3)          (-2,-3,-2)
(-2,-3,-3)          (-3,-2,-4)          (-2,-2,-3)
(-3,-2,-4)          (-4,-2,-3)          (-3,-2,-3)
~~~
Each listed endpoint lies in \(c-\{0,1\}^3\) for its listed cell \(c\), and is a half-weight start, so these are genuine edges. Alternating the mass equations on this 7-cycle forces mass 1/2 at every cycle vertex.

The graph of the fourteen half-weight start residues modulo 4 is connected, as witnessed by this spanning tree:
~~~
012–021  012–023  012–102  012–302
021–032  021–120  021–320
102–211  102–213  102–231  102–233
211–200  211–222
~~~
For every listed pair, the two residues differ cyclically by at most 1 in each coordinate. Choosing suitable representatives lets them cover a common half-grid cell. They exhaust the admissible starts of that cell since both have original weight 1/2. Every edge can be lifted at any chosen representative of its initial residue, by \(4\mathbb Z^3\) translation. Thus every actual graph vertex can follow a lifted residue path to a translate of one fixed vertex of the displayed odd cycle. The translated cycle is still a literal odd cycle; it forces mass 1/2 there, and the edge equations propagate that value along the path. Every start in \(S_{1/2}\) therefore has mass 1/2. This proves uniqueness on the stated support.

## 3. Extremality in the full set of weak complements

If \(\nu=\lambda\nu_1+(1-\lambda)\nu_2\) with \(0<\lambda<1\) and each \(\nu_i\) a positive weak complement tiling measure, positivity implies that each \(\nu_i\) vanishes outside \(S/2\). Then \(\nu_i+\delta_0\) is a covering measure supported on \(S/2\); uniqueness from Section 2 gives \(\nu_i+\delta_0=\mu\). Hence \(\nu_1=\nu_2=\nu\) and \(\nu\) is extreme in the full convex set. Its mass-1/2 atoms make it nonproper. □

The exact construction and proof were independently audited within this project. No external peer review or Lean verification is claimed.
