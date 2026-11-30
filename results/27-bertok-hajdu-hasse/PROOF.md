# A counterexample to the Bertók–Hajdu exponential local–global conjecture

**Full disproof of the integer conjecture in §1 of [Bertók and Hajdu, Math. Comp. 85 (2016), 849–860](https://doi.org/10.1090/mcom/3002)** ([open preprint, equations (1.1)–(1.2)](https://arxiv.org/abs/1407.6499)). Their conjecture says that if an exponential equation of their stated form has no solution with nonnegative integer exponents, then it has no such solution modulo some integer modulus. The counterexample uses three signed, nonzero integer coefficients and one fixed positive integer base per term, as permitted by the statement. No claim is made about distinct local–global principles formulated only for multiplicative groups of units or allowing other kinds of global solutions.

## The equation

The following equation has **no** solution in nonnegative integers \(a,b,c\), yet it is solvable modulo every integer \(m\ge2\):
\[
  32\cdot 2^a+243\cdot 3^b-7776\cdot 6^c=1.
\]
Writing \(X=a+5,\ Y=b+5,\ Z=c+5\), this is
\[
  2^X+3^Y-6^Z=1,\qquad X,Y,Z\ge5.
\]

## A solution modulo every modulus

Fix \(m\ge2\). Put \(t=5\,\varphi(m)\) and use \(X=Y=Z=t\). We have
\[
  2^t+3^t-6^t-1=-(2^t-1)(3^t-1).
\]
For each prime power \(p^e\) exactly dividing \(m\), \(\varphi(p^e)\mid\varphi(m)\). At least one of 2 and 3 is a unit modulo \(p^e\), and that base raised to \(t\) is 1 modulo \(p^e\) by Euler's theorem. Thus \(p^e\) divides the product on the right. This holds for every prime power in \(m\), so the original congruence has the common exponent choice \(a=b=c=t-5\ge0\).

## No integer solution

Suppose \(X,Y,Z\ge5\) give an integer solution and let \(h=\min\{X,Y,Z\}\). Reducing the equation modulo \(3^h\) and \(2^h\) gives
\[
  2^X\equiv1\pmod{3^h},\qquad 3^Y\equiv1\pmod{2^h}.
\]
The multiplicative orders are
\[
  \operatorname{ord}_{3^h}(2)=2\cdot3^{h-1},\qquad
  \operatorname{ord}_{2^h}(3)=2^{h-2}.
\]
For the first order, an exponent giving 1 is even and \(v_3(4^j-1)=1+v_3(j)\). For the second, an exponent giving 1 is even and \(v_2(9^j-1)=3+v_2(j)\). These valuation formulas follow from lifting the exponent (or from successively cubing a number congruent to 1 modulo 3, respectively doubling the exponent of a number congruent to 1 modulo 8).

It follows that \(X\ge 2\cdot3^{h-1}>3h\) and \(Y\ge2^{h-2}>h\). Both strict inequalities hold already at \(h=5\) and then persist by multiplication. Hence neither \(X\) nor \(Y\) attains the minimum; \(h=Z\). But the proposed equation also gives \(2^X<6^Z<2^{3Z}\), so \(X<3Z=3h\), a contradiction.

The argument covers every modulus and every allowable global exponent. The [finite Python replay](verify.py) is a supplementary check, not a substitute for these universal arguments. The [second derivation](SECOND-DERIVATION.md) includes a smaller-coefficient example.
