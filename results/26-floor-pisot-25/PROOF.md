# The floor Pisot sequence T(2,5): an all-index proof

**Theorem.** Let \(a_0=2,\ a_1=5\) and \(a_{n+2}=\lfloor a_{n+1}^2/a_n\rfloor\) for \(n\ge0\). Then for every \(n\ge6\),
\[
a_n=3a_{n-1}-2a_{n-2}+a_{n-3}-a_{n-6}.
\]
This is the conjectured recurrence in [OEIS A018914](https://oeis.org/A018914).

## The linear candidate

Start at \(w_0,\ldots,w_4=9,21,49,113,261\), and define
\[
w_{n+5}=2w_{n+4}+w_{n+2}+w_{n+1}+w_n.
\]
The coefficient sum is 5, so \(w_n\equiv1\pmod4\) for all \(n\), and \(u_n=(w_n-1)/4\) is integral. The relation on \(u\) is the same with an extra \(+1\) on the right. Subtracting successive instances gives the desired sixth-order recurrence, since
\[
(X-1)(X^5-2X^4-X^2-X-1)=X^6-3X^5+2X^4-X^3+1.
\]
The first five successive ratios of \(w\), including \(w_5/w_4=601/261\), lie in \([23/10,7/3]\). Every subsequent ratio is a positively weighted mean of earlier ratios, by dividing consecutive instances of the positive recurrence. Thus the same bounds hold at every index.

## Controlling the nonlinear floor update

Put \(D_n=w_nw_{n+2}-w_{n+1}^2\) and \(S_n=w_{n+2}-2w_{n+1}+w_n\). The ratio bounds give
\[
\frac{169}{100}w_n\le S_n
=\left(\frac{w_{n+2}}{w_{n+1}}-2\right)w_{n+1}+w_n
\le\frac{16}{9}w_n.
\]

Let \(A\) be the \(5\)-by-\(5\) matrix with a first superdiagonal of ones and last row \((1,1,1,0,2)\), other entries zero. The vector of second minors of the adjacent length-five columns of \(w\) advances by the \(10\)-by-\(10\) matrix \(M\) of second minors of \(A\), whose rows and columns are indexed by the two-element subsets in lexicographic order. Its first component is \(D_n\). The following exact identity is checked by direct matrix multiplication in the included standard-library certificate:
\[
M^{17}=\sum_{j=0}^9 c_j M^j,\quad
(c_0,\ldots,c_9)=(136,-172,-276,245,-220,-1324,1240,868,12,-380).
\]
Hence \(D_{n+17}=\sum_{j=0}^9c_jD_{n+j}\). Exact checks give \(|D_n|\le w_n\) at \(n=11,\ldots,27\). If the bound holds at the needed inputs then
\[
|D_{n+17}|\le\sum_{j=0}^{9}|c_j|w_{n+j}
\le w_{n+17}\sum_{j=0}^{9}|c_j|(10/23)^{17-j}
<\frac9{10}w_{n+17}.
\]
The last sum equals \(126928491906926000000000/141050039560662968926103<9/10\). Strong induction proves the bound at all \(n\ge11\).

Expansion gives \(16(u_{n+1}^2-u_nu_{n+2})=S_n-D_n\). For \(n\ge11\) this lies between \((69/100)w_n>0\) and \((25/9)w_n<4(w_n-1)=16u_n\), since \(w_n\ge9\). The first eleven unscaled gaps \(u_{n+1}^2-u_nu_{n+2}\) are
\[
1,4,4,25,10,16,164,484,1204,1435,1556,
\]
each strictly between \(0\) and \(u_n\). Dividing by the positive \(u_n\) proves \(u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor\) for every \(n\). The starting values are \(u_0=2,u_1=5\). It follows by induction that \(a=u\), proving the theorem.

The checker verifies a fixed matrix identity and the finite induction bases; the proof is not an assertion about only the finite checked range.
