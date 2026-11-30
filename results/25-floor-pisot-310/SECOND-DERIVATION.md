# Independent spectral proof of A018920

Put \(b_0,\ldots,b_5=(3,10,33,108,353,1153)\) and let \(b_n\) follow the proposed sixth-order recurrence. We will verify \(b_n>0\) and \(0\le\Delta_n=b_{n+1}^2-b_nb_{n+2}<b_n\) for every \(n\ge0\).

The characteristic polynomial is
\[
P(X)=X^6-3X^5-X^4+X^2+X+1=(X-1)F(X),
\qquad F(X)=X^5-2X^4-3X^3-3X^2-2X-1.
\]
The five disks of radius \(r=1/100\) around \(3.266,\ -0.622\pm0.403i,\ -0.011\pm0.747i\) each contain exactly one root of \(F\). To check this, write \(F(z_0+w)=\sum_{j=0}^{5}h_jw^j\), take the usual real-imaginary coordinate norms on \(\mathbb C\), and compare
\[
L=\|h_0\|_1+\sum_{j=2}^{5}\|h_j\|_1r^j,\qquad
R=r\|h_1\|_\infty.
\]
The exact rational table, computed from the binomial expansion, is:

| Center | \(\lceil10^6L\rceil\) | \(\lfloor10^6R\rfloor\) |
|---|---:|---:|
| \(3.266\) | 18940 | 1726006 |
| \(-0.622\pm0.403i\) | 1904 | 22497 |
| \(-0.011\pm0.747i\) | 3257 | 44945 |

Rouché's theorem gives the claim. The unique real root \(\alpha\) lies between \(3\) and \(7/2\); each of the other four roots \(\rho\) satisfies \(|\rho|<4/5\). The displayed centers and radii also show that pairwise distances between any two roots of \(P\), including the root \(1\), exceed \(1/2\).

The generating function is \(N(z)/(z^6P(1/z))\), where \(N(z)=3+z-z^3-z^4-z^5\), obtained by multiplying the first terms by the denominator. The coefficient of \(\beta^n\) for a root \(\beta\) is, by partial fractions,
\[
c_\beta=\frac{\beta^5 N(1/\beta)}{P'(\beta)}
=\frac{3\beta^5+\beta^4-\beta^2-\beta-1}{P'(\beta)}.
\]
In particular \(c_1=-1/10\). The dominant coefficient \(B=c_\alpha>1/4\) because its numerator exceeds \(2\alpha^5\) and \(0<P'(\alpha)<7\alpha^5\). The latter inequalities follow from conjugation and \(P'(\alpha)=6\alpha^5-15\alpha^4-4\alpha^3+2\alpha+1\). For each of the other four roots, the numerator has modulus less than 4 by \(|\rho|<4/5\), and the denominator exceeds \(2^{-5}\) by root separation. Thus
\[
b_n=B\alpha^n-\frac1{10}+E_n,\qquad |E_n|<512(4/5)^n.
\]

For \(n\ge60\) the error bound is less than \(1/1000\). Put \(L_n=B\alpha^n>1\), \(e_n=-1/10+E_n\). Expansion gives
\[
\frac{\Delta_n}{L_n}
=2\alpha e_{n+1}-\alpha^2e_n-e_{n+2}
+\frac{e_{n+1}^2-e_ne_{n+2}}{L_n}.
\]
The constant part is \((\alpha-1)^2/10\), strictly between \(2/5\) and \(5/8\). The remaining linear error is at most \((2\alpha+\alpha^2+1)/1000<1/40\), and the last fraction has modulus less than \(2(101/1000)^2<1/40\). Hence
\[
0<\frac7{20}<\frac{\Delta_n}{L_n}<\frac{27}{40}<\frac45<\frac{b_n}{L_n}.
\]
This proves the floor inequalities in the tail. For \(0\le n<60\) the accompanying exact arithmetic checker verifies them directly (the minimum and maximum ratios \(\Delta_n/b_n\) are \(11/353\) and \(9/10\)). Thus the candidate obeys the defining floor update for all indices and starts with \(3,10\), proving the claimed recurrence.
