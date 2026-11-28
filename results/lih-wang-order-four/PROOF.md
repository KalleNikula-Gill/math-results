# Lih–Wang permanent inequality in order four

For every 4×4 doubly stochastic matrix A and α∈[1/2,1], this shows per(αJ₄+(1−α)A)≤α per(J₄)+(1−α)per(A), where J₄ has entries 1/4. The proof also treats the stated special uniform-row family in larger dimensions. It does not establish the general higher-order inequality. Formal verification in Lean has not been completed.

## Proof for \(n=4\)

Write \(H=A-J_4\), \(s=1-\alpha\), \(V=\sum_{i,j}h_{ij}^2\), and \(C=\sum_{i,j}h_{ij}^3\). The quartic estimate that makes the proof work is
\[
\boxed{\operatorname{per}(H)\ge -\frac{V^2}{28}}
\tag{1}
\]
for every real \(4\times4\) matrix with zero row and column sums. A sum-of-squares proof appears below.

The other estimate follows directly from Cauchy–Schwarz. Since \(\sum a_{ij}=4\) and \(\sum a_{ij}h_{ij}=V\),
\[
V^2
\le 4\sum_{i,j}a_{ij}h_{ij}^2
=V+4C.
\tag{2}
\]
This step also works in every order, giving \(V^2\le V+nC\).

Let \(D(s)\) be the proposed right-hand side minus the left-hand side. The order-four expansion gives
\[
\frac{D(s)}{s(1-s)}
=\frac V{16}+\frac{1+s}{6}C+(1+s+s^2)\operatorname{per}(H).
\]
Set \(\lambda=2(1+s)/3\). For \(0<s\le1/2\), we have \(\lambda\le1\), and (2) gives
\[
\frac V{16}+\frac{1+s}{6}C
=\frac{1-\lambda}{16}V+\frac{\lambda}{16}(V+4C)
\ge \frac{1-\lambda}{16}V+\frac{\lambda}{16}V^2.
\]
Combining this with (1) and factoring yields
\[
\boxed{
\frac{D(s)}{s(1-s)}
\ge (1-2s)\left(\frac V{48}+\frac{1+3s}{168}V^2\right)\ge0.
}
\]
At \(s=0\) the original inequality is an equality. This proves the full order-four claim.

## Proof of the quartic estimate

Let
\[
S=\begin{pmatrix}
1&1&1\\
1&-1&-1\\
-1&1&-1\\
-1&-1&1
\end{pmatrix}.
\]
The columns of \(S/2\) form an orthonormal basis of \(\mathbf1^\perp\). Hence every centered \(H\) has the form
\[
H=\tfrac14 STS^\top,\qquad
T=\begin{pmatrix}a&b&c\\d&e&f\\g&h&i\end{pmatrix},
\qquad L=\|T\|_F^2=\|H\|_F^2.
\]
It suffices to certify that \(L^2+28\operatorname{per}(H)\ge0\).

Let \(G\) consist of the 72 transformations of \(T\) obtained by independently permuting rows and columns and optionally transposing. Define
\[
\begin{aligned}
R&=bde+bgh+cdf+cgi,\\
M&=a(2a^2-b^2-c^2-d^2-g^2+e^2+f^2+h^2+i^2),\\
N&=aeh+bdh+beg.
\end{aligned}
\]
The following is a polynomial identity, with \((w,F)\) running over the table:
\[
4032L^3+441L\,\operatorname{per}(STS^\top)
=\sum_{(w,F)} w\sum_{\gamma\in G}F(\gamma T)^2.
\tag{3}
\]

| \(w\) | \(F(T)\) |
|---:|---|
| 1920 | \(e(ae+bd)\) |
| 1560 | \(aei\) |
| 1620 | \(a(ei+fh)\) |
| 567 | \(a^3+R\) |
| 174 | \(M\) |
| 141 | \(M+R\) |
| 1116 | \(a(d^2-g^2-e^2-f^2+h^2+i^2)\) |
| 288 | \(2a(d^2-g^2)+bde-bgh+cdf-cgi\) |
| 546 | \(a(e^2-f^2-h^2+i^2)\) |
| 1896 | \(N\) |
| 140 | \(afi+cdi+cfg-N\) |

The supplied certificate verifies (3) by expanding the permanent from its definition and comparing all \(3{,}003\) degree-six monomial coefficients using integer arithmetic. The verifier runs with standard Python. See `verify_permanent_order_four.py`.

Since \(STS^\top=4H\), the left side of (3) is exactly
\[
4032L\bigl(L^2+28\operatorname{per}(H)\bigr).
\]
Every weight on the right is positive. Dividing by \(4032L\) proves (1) when \(L>0\), and \(L=0\) gives \(H=0\).

## An extension to larger matrices

The order-four proof also applies whenever \(4\mid n\) and all but four rows of \(A\) are uniform. To see this, partition the columns uniformly at random into four labeled groups of size \(n/4\). In each of the four exceptional rows, sum the entries within each group. The resulting \(4\times4\) matrix \(B\) is doubly stochastic because the exceptional rows contribute total mass \(4/n\) to each original column.

Let \(q\) be the probability that the four exceptional rows independently choose distinct original columns. Then
\[
\operatorname{per}(A)=q\frac{(n-4)!}{n^{n-4}}.
\]
Given four distinct chosen columns, the probability that they belong to distinct groups is \(4!(n/4)^4/[n(n-1)(n-2)(n-3)]\). Consequently,
\[
\frac{\mathbb E\operatorname{per}(B)}{\operatorname{per}(J_4)}
=\frac{\operatorname{per}(A)}{\operatorname{per}(J_n)}.
\]
Grouping commutes with mixing with \(J_n\), so averaging the proved order-four inequality gives the desired inequality for this family. For arbitrary \(A\), the higher centered subpermanents beginning with \(\sigma_5(H)\) are the part my argument does not control.
