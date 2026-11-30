# Wilson's ceiling Pisot sequence L(6,10): an all-index proof

**Theorem.** Define \(a_0=6,\ a_1=10\) and \(a_{n+2}=\lceil a_{n+1}^2/a_n\rceil\) for \(n\ge0\). Then for every \(n\ge4\),
\[
a_n=3a_{n-1}-3a_{n-2}+2a_{n-3}-a_{n-4}.
\]

The source conjecture is [David W. Wilson's OEIS A048587](https://oeis.org/A048587). This proof uses only exact identities, rational inequalities, and induction.

## 1. The linear candidate

Set \(w_0=5,\ w_1=9,\ w_2=16\), and define
\[
w_{n+3}=2w_{n+2}-w_{n+1}+w_n.
\]
Put \(u_n=w_n+1\). Subtracting consecutive instances of \(u_{n+3}=2u_{n+2}-u_{n+1}+u_n-1\) gives the desired fourth-order recurrence for \(u\).

The \(w_n\) are positive and satisfy
\[
\frac53\le\frac{w_{n+1}}{w_n}\le2.
\]
Indeed the initial ratios \(9/5,16/9\) are in that interval. If the current two ratios are \(r=w_{n+1}/w_n,\ s=w_{n+2}/w_{n+1}\), the next is \(2-(1-1/r)/s\), at least \(2-(1/2)/(5/3)=17/10\) and at most \(2\). This proves the claim by induction.

## 2. Exact control of the ceiling gap

Define \(D_n=w_nw_{n+2}-w_{n+1}^2\) and \(S_n=w_{n+2}-2w_{n+1}+w_n\). The cubic recurrence gives \(S_n=w_{n-1}\) for \(n\ge1\). We have
\[
D_{n+4}=D_n-D_{n+1}-D_{n+2}.
\]
To see this, take the cross minors (in the order \(01,02,12\)) of the adjacent column vectors \((w_n,w_{n+1},w_{n+2})^{\mathsf T}\) and \((w_{n+1},w_{n+2},w_{n+3})^{\mathsf T}\). Their first component is \(D_n\). Both vectors advance under
\[
A=\begin{pmatrix}0&1&0\\0&0&1\\1&-1&2\end{pmatrix}.
\]
The vector of minors advances under the second compound matrix
\[
M=\begin{pmatrix}0&0&1\\-1&0&2\\0&-1&1\end{pmatrix}.
\]
Direct multiplication gives \(M^4=I-M-M^2\), proving the asserted scalar identity.

For \(n=2,3,4,5\), the pairs \((D_n,S_n)\) are \((0,9),(7,16),(3,28),(-11,49)\), so \(2|D_n|\le S_n\). If this bound is known at \(n,n+1,n+2\) with \(n\ge2\), then the ratio bound on \(S\) gives
\[
2|D_{n+4}|\le S_n+S_{n+1}+S_{n+2}
\le \left((3/5)^4+(3/5)^3+(3/5)^2\right)S_{n+4}
=\frac{441}{625}S_{n+4}.
\]
Strong induction therefore gives \(2|D_n|\le S_n\) for every \(n\ge2\).

Expanding the shifted gap gives \(u_nu_{n+2}-u_{n+1}^2=D_n+S_n\). For \(n\ge2\) this is at least \(S_n/2>0\) and at most \(3S_n/2\le9w_n/10<u_n\). At \(n=0,1\) the corresponding gaps are \(2,1\), also strictly between \(0\) and \(u_n\). Thus
\[
u_{n+2}-1<\frac{u_{n+1}^2}{u_n}<u_{n+2}
\]
for all \(n\ge0\). The ceiling of the middle expression is \(u_{n+2}\). As \(u_0=6,u_1=10\), induction gives \(a_n=u_n\) at every index. This proves the theorem.

## Verification and scope

The companion checker verifies the finite bases, matrix identity, and rational induction constants exactly. The induction is what proves the unbounded statement; a separate direct prefix replay is only a check. The related nearest-integer sequence \(E(6,10)\), OEIS A020718, uses a different rounding rule and is not the subject of this theorem.
