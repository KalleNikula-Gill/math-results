# Divisibility in 2-cycles of the subprime recurrence

## Result and scope

For any integers \(c_1,c_2\) with \(c_1\ne0\), every two-cycle of
\[
x_n=C(c_1x_{n-1}+c_2x_{n-2})
\]
has a term dividing the other. This proves the 2-cycle divisibility conjecture in the nonzero-coefficient setting of Ponomarenko–Rhinehart–Schwarz–Tong, *On Subprime Recurrences*, Conjecture 10, and allows \(c_2=0\) as well.

If the printed phrase “integers \(c_1,c_2\)” is read literally to permit \(c_1=0\), the unrestricted conjecture is false: \(c_1=0,c_2=2\) admits the exact period-two orbit \([2,3]\), as \(C(4)=2\) and \(C(6)=3\). Neither 2 nor 3 divides the other.

## Proof for \(c_1\ne0\)

Here \(C(z)=z\) when \(|z|\) is not composite; otherwise \(C(z)=z/\operatorname{lpf}(|z|)\), with \(\operatorname{lpf}\) the least prime factor. For a 2-cycle \([x,y]\),
\[
C(c_1y+c_2x)=x,\qquad C(c_1x+c_2y)=y.
\]
If one term is zero and the other is not, the nonzero one divides zero. The all-zero orbit is not of exact period two, and \(0\mid0\) under divisibility defined by existence of an integer multiple.

Suppose neither term divides the other. Let \(g=\gcd(|x|,|y|)>0\), and write \(x=ga,\ y=gb\). Then \(a,b\) are coprime integers with \(A=|a|>1,\ B=|b|>1\), so \(A\ne B\).

There are positive integers \(p,q\), each either 1 or the prime divided out by \(C\), such that
\[
c_1b=(p-c_2)a,\qquad c_1a=(q-c_2)b.
\]
Since \(a,b\) are coprime, both divide \(c_1\), so \(c_1=mab\) for some nonzero integer \(m\). The two identities now give
\[
p=c_2+mb^2,\qquad q=c_2+ma^2.
\]

If \(p>1\), then \(p\) is the least prime divisor of \(|px|\). Every prime divisor of \(A\) divides \(|x|\) and hence \(|px|\), so \(p\) is at most such a divisor and therefore \(p\le A\). If \(p=1\), the same bound holds. Similarly \(q\le B\). Thus
\[
|p-q|\le\max(A,B)-1.
\]
But since \(m\ne0\) and \(A\ne B\),
\[
|p-q|=|m||B^2-A^2|=|m|\,|B-A|(A+B)\ge A+B,
\]
a contradiction. The reasoning does not restrict the signs of any coefficients or cycle terms.

## Exactly what happens when \(c_1=0\)

Each term of a 2-cycle independently satisfies \(C(c_2z)=z\). For nonzero \(z\), the map preserves input sign, so \(c_2>0\). The input \(c_2z\) differs from \(z\) either by factor 1 or by a prime, so \(c_2=1\) or \(c_2\) is prime.

- \(c_2=1\): the fixed nonzero values are those with noncomposite absolute value, including all signed primes and \(\pm1\). Hence \([2,3]\) is a nondividing 2-cycle.
- \(c_2=p\) prime: a nonzero \(z\) is fixed exactly when \(|z|\ge2\) and all prime factors of \(|z|\) are at least \(p\). In particular \([p,q]\) is a nondividing 2-cycle for any larger prime \(q\).
- Other \(c_2\): no nonzero fixed values, hence no exact period-two orbit.

Therefore the divisibility statement holds for all \(c_1\ne0\), and the exact exceptional coefficient pairs in the unrestricted formulation have \(c_1=0\) and \(c_2=1\) or a positive prime.
