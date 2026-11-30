# The floor Pisot sequence T(3,10): an all-index proof

**Theorem.** Let \(a_0=3,a_1=10\) and \(a_{n+2}=\lfloor a_{n+1}^2/a_n\rfloor\) for \(n\ge0\). Then for every \(n\ge6\),
\[
a_n=3a_{n-1}+a_{n-2}-a_{n-4}-a_{n-5}-a_{n-6}.
\]
The formula was proposed in [OEIS A018920](https://oeis.org/A018920).

## Linear candidate and exact ratio bounds

Take \(w_0,\ldots,w_4=31,101,331,1081,3531\) and let
\[
w_{n+5}=2w_{n+4}+3w_{n+3}+3w_{n+2}+2w_{n+1}+w_n.
\]
Every \(w_n\) is \(1\pmod {10}\), by induction, since the coefficients sum to 11. Thus \(u_n=(w_n-1)/10\) is an integer. Subtracting consecutive versions of the affine relation \(u_{n+5}=2u_{n+4}+3u_{n+3}+3u_{n+2}+2u_{n+1}+u_n+1\) gives the asserted order-six recurrence for \(u_n\).

The initial four successive ratios \(w_{i+1}/w_i\) lie in \([3,7/2]\). The fifth ratio is \(w_5/w_4=11531/3531\), also in that interval. Every subsequent ratio is a positively weighted mean of five earlier ratios (divide two successive instances of the positive recurrence). Therefore all ratios are in \([3,7/2]\), and \(w_n\ge31\).

## Induction on the multiplicative residual

Define \(D_n=w_nw_{n+2}-w_{n+1}^2\) and \(S_n=w_{n+2}-2w_{n+1}+w_n\). Applying the ratio bounds first to \(w_{n+2}/w_{n+1}\) then to \(w_{n+1}/w_n\) gives
\[
4w_n\le S_n=(w_{n+2}/w_{n+1}-2)w_{n+1}+w_n\le(25/4)w_n.
\]

The following finite matrix identity gives a useful induction for \(D_n\). Let \(A\) be the \(5\)-by-\(5\) shift matrix with ones on the first superdiagonal and last row \((1,2,3,3,2)\), all other entries zero. Let \(M\) be its matrix of second minors, indexed by the ten pairs \(0\le i<j<5\) in lexicographic order:
\[
M_{(i,j),(k,l)}=A_{ik}A_{jl}-A_{il}A_{jk}.
\]
The vector of minors of the two adjacent length-five columns of \(w\) is advanced by \(M\), and its first coordinate is \(D_n\). Direct exact matrix multiplication (replay included) gives
\[
M^{12}=\sum_{j=0}^9 c_jM^j,\quad
(c_0,\ldots,c_9)=(-1,6,-14,22,-40,80,-112,54,18,8).
\]
Thus \(D_{n+12}=\sum_{j=0}^9c_jD_{n+j}\).

The twelve exact checks at \(8\le n\le19\) give \(|D_n|\le w_n\). To propagate this bound, if it holds at the ten input positions then, since \(w_{i+1}\ge3w_i\),
\[
|D_{n+12}|\le\sum_{j=0}^9|c_j|w_{n+j}
\le\frac{498727}{531441}\,w_{n+12}<w_{n+12}.
\]
The displayed fraction is exactly \(\sum_{j=0}^9|c_j|3^{j-12}\). Strong induction gives the bound for all \(n\ge8\).

## Verifying the floor rule

By expansion,
\[
100(u_{n+1}^2-u_nu_{n+2})=S_n-D_n.
\]
For \(n\ge8\), this lies between \(3w_n\) and \((29/4)w_n\); the latter is strictly less than \(10(w_n-1)=100u_n\) since \(w_n\ge31\). For \(n=0,\ldots,7\) the residuals on the left are, respectively,
\[
100,\ 900,\ 1500,\ 8500,\ 1100,\ 85600,\ 224800,\ 498400.
\]
They are also strictly positive and below \(100u_n\), using \(w_0,\ldots,w_7=31,101,331,1081,3531,11531,37661,123001\). Consequently \(u_{n+2}\le u_{n+1}^2/u_n<u_{n+2}+1\) at every index. With \(u_0=3,u_1=10\), the sequences \(a\) and \(u\) agree by induction.

### Verification and scope

The included standard-library checker verifies the exact finite matrix identity, the induction inputs and rational constants, as well as an independent direct prefix replay. The induction, not the prefix test, proves the statement at every index. A separate proof uses algebraic root isolation and geometric error bounds.
