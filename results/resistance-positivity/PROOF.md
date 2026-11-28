# A 74-vertex 38/25-tough graph forcing negative resistance curvature

For integers \(m\ge1\) and \(\ell\ge2\), construct a finite simple graph \(G_{m,\ell}\) as follows.

* Take \(m\) disjoint four-vertex paths \(x_i-y_i-z_i-t_i\).
* For each path add two vertices \(a_i,b_i\). Join \(a_i\) to all four vertices of its path, and \(b_i\) to the two middle vertices \(y_i,z_i\).
* Make the \(2m\) vertices \(a_i,b_i\) into one clique.
* Add \(\ell\) universal vertices. There are no other edges.

The principal counterexample is \(G_{12,2}\), on 74 vertices, with toughness exactly \(38/25>3/2\). Under every positive conductance assignment some vertex has strictly negative Devriendt–Lambiotte resistance curvature.

## Exact toughness

Let \(S\) be a vertex set whose removal leaves at least two components. All universal vertices belong to \(S\). For module \(i\), let \(s_i\) be the number of its six vertices in \(S\), so \(|S|=\ell+\sum_i s_i\).

All surviving clique vertices \(a_i,b_i\), if any, lie in one component, called the core. Every other component is confined to one path. Let \(h_i\) be the number of such components in path \(i\) (if no clique vertex survives anywhere, all remaining path components are counted). Then \(h_i\le2\) and \(3h_i\le2s_i\), as follows:

1. If \(a_i\) survives, every survivor in its path is in the core, so \(h_i=0\).
2. If \(a_i\) is deleted but \(b_i\) survives, every retained middle vertex is in the core. A component outside the core can only be a surviving isolated endpoint whose neighboring middle vertex has been deleted. Thus \(h_i\le2\) and \(s_i\ge1+h_i\), which implies \(3h_i\le2s_i\).
3. If both \(a_i,b_i\) are deleted and no path vertex is deleted, then \(s_i=2\) and \(h_i=1\). If any path vertex is deleted, \(s_i\ge3\) and \(h_i\le2\), since every induced subgraph of the four-vertex path has at most two components.

Writing \(c=c(G_{m,\ell}-S)\), we have \(c\le1+\sum_i h_i\le2m+1\), so
\[
 \frac{|S|}{c}\ge \frac32+\frac{\ell-3/2}{c}
 \ge\frac32+\frac{\ell-3/2}{2m+1}=\frac{3m+\ell}{2m+1}.
\]
Equality holds by deleting all universal vertices and, for every path, deleting \(a_i,y_i,z_i\). This leaves the clique on the \(b_i\) and \(2m\) isolated endpoints. Hence the toughness is exactly \((3m+\ell)/(2m+1)\).

## Exact weighted spanning-tree obstruction

Assign weights
\[
 w(x_i)=w(t_i)=0,\quad w(y_i)=w(z_i)=1,\quad
 w(a_i)=w(b_i)=2,\quad w(u)=4\quad\text{for each universal }u.
\]
For each edge \(st\), charge \(w(s)+w(t)\). The sum of vertex weights is \(6m+4\ell\).

Kruskal's algorithm gives the exact minimum spanning-tree cost. The two cost-one edges per path join each endpoint to its neighboring middle vertex. At cost two, the middle edge and the two edges from \(a_i\) to the endpoints join the resulting two path pairs and \(a_i\), and precisely two of those edges are taken. At cost three, \(b_i\) joins that component by one of its middle-vertex edges. No edge between modules or incident to a universal vertex costs less than four. At cost four the module components and all universal vertices become connected: the port clique joins the modules, and each universal vertex can join by an edge to any endpoint of a path. Thus
\[
 \min_T \sum_{st\in E(T)}(w(s)+w(t))
 =m(2\cdot1+2\cdot2+3)+4(m+\ell-1)
 =13m+4\ell-4.
\]
For \(m\ge4\ell+4\) this is at least \(12m+8\ell=2\sum_s w(s)\), with strict inequality for \(m>4\ell+4\). In the equality case there is also a strictly heavier tree: choose cost-four edges from two universal vertices to the same path endpoint in a minimum tree, with each universal attached as a leaf and the modules connected through their clique ports. Replace one of those universal-to-endpoint edges by the cost-eight edge between those two universal vertices. The result is still a spanning tree.

## Curvature implication

Under any positive conductances let \(T\) be the random spanning tree with probability proportional to the product of its edge conductances. Its edge marginals are \(c_{st}R_{\rm eff}(s,t)\) by the transfer-current identity (or the derivative of the weighted matrix-tree theorem). Hence the Devriendt–Lambiotte vertex curvature equals \(1-\tfrac12 \mathbb E[\deg_T(s)]\).

For \(m\ge4\ell+4\), every spanning tree has \(\sum_s w(s)\deg_T(s)\ge2\sum_s w(s)\). At least one tree has strict inequality, and it has positive probability because the conductances are all positive. Therefore
\[
 \mathbb E\!\left[\sum_s w(s)\deg_T(s)\right]>2\sum_s w(s).
\]
Some positive-weight vertex has expected tree degree strictly above two, hence strictly negative curvature.

For \(m=12,\ell=2\), there are 74 vertices, the toughness is \((36+2)/(24+1)=38/25\), and the minimum weighted spanning-tree cost is \(160=2\sum_s w(s)\). For \(m=13,\ell=2\) the inequality on the minimum itself is strict (173 versus 172). More generally \(m=4\ell+4\) gives examples of toughness
\[
 \frac{13\ell+12}{8\ell+9}\ \longrightarrow\ \frac{13}{8}
\]
from below as \(\ell\to\infty\). Thus any universal sufficient toughness threshold for all-positive resistance curvature is at least \(13/8\).

Local exact replay: run python3 check_counterexample.py from this directory.
