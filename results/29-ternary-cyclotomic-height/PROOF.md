# Answer to the Gallot–Moree–Wilms question for q ≡ −2 (mod p)

**Theorem.** If p<q are odd primes and q ≡ −2 (mod p), then
$$
M(p;q)=\max_{\substack{r>q\\r\,\text{prime}}}\|\Phi_{pqr}\|_{\infty}=\frac{p+1}{2}.
$$

This gives the lower bound for every pair, including the range q≤p²/2.
The proof below needs no prior coefficient bound or finite computation.
Dirichlet's theorem supplies a prime in a specified invertible residue class.

**Source and scope.** This is [Question 49](https://msp.org/involve/2011/4-4/involve-v4-n4-p02-p.pdf#page=23)
in Gallot, Moree and Wilms, *The family of ternary cyclotomic polynomials with one free prime*,
Involve 4 (2011), 317–341. The paper’s Theorem 27(b) settles $q>p^2/2$.
Here the proof covers every eligible pair, including $q\le p^2/2$, and produces infinitely many primes $r$ attaining the height.

[Independent coefficient derivation](SECOND-DERIVATION.md) · [Exact large-index example](LARGE-EXAMPLE.txt)

## 1. Binary coefficients and the exact ternary reduction

Let p=2h+1, q=ℓp−2 (thus ℓ is odd and ℓ≥3), N=pq,
F=(p−1)(q−1), and ρ=(h+1)ℓ−2. Write [z]_n for the least
nonnegative residue of z modulo n. Each i in [0,N) has unique binary
coordinates (u,v) with 0≤u<q, 0≤v<p and i=[up+vq]_N.
The coefficient A(i) of X^i in Φ_{pq}(X) is

- +1 if u≤ρ and v<h, in which case i=up+vq;
- −1 if u>ρ and v≥h, in which case i=up+(v−p)q;
- 0 otherwise.

Indeed (ρ+1)p+hq=N+1, so the two claimed nonzero blocks give
```
(Σ_{u=0}^ρ X^{up})(Σ_{v=0}^{h−1} X^{vq})
 − X^{−N}(Σ_{u=ρ+1}^{q−1} X^{up})(Σ_{v=h}^{p−1} X^{vq}).
```
The indicated exponents belong to [0,N), and multiplication by
(1−X^p)(1−X^q) gives (1−X)(1−X^N), proving the formula.

Let B_s(u,v) be A(i) if i≤s and 0 otherwise, for the canonical i
at (u,v). Given a prime r>q and coefficient exponent K≥0, set
t=[r^(−1)]_N, s=⌊K/r⌋, and (u_0,v_0) the coordinates of [tK]_N.
Set a=[t]_p and w=[p^(−1)t]_q. Then the coefficient of X^K in
Φ_{pqr}(X) equals
```
Σ_{m=0}^{p−1} (B_s(u_m,v_m) − B_s(u_m,[v_m−a]_p)),
u_m=[u_0−wm]_q, v_m=[v_0−ham]_p.                    (1)
```
Here q^(−1)≡h (mod p). To derive (1), use
Φ_{pqr}(X)=Φ_{pq}(X^r)/Φ_{pq}(X) and
```
1/Φ_{pq}(X) = (Σ_{m=0}^{p−1}(X^m−X^{m+q})) (Σ_{j≥0} X^{jN}).
```
For each m and η=0,1, the canonical binary index is
i=[t(K−m−ηq)]_N. Its contribution is (−1)^η A(i) precisely when
ri≤K: given this inequality, K−ri has residue m+ηq in [0,N),
so K−ri≥m+ηq automatically.

Conversely, choose 1≤a<p, 1≤w<q, 0≤u_0<q, 0≤v_0<p,
and 0≤s<F. Define t by t≡a (mod p), t≡pw (mod q). Dirichlet
gives a prime r>N+F with rt≡1 (mod N), since t is a unit.
For U=[u_0p+v_0q]_N set K=sr+[r(U−s)]_N. Then ⌊K/r⌋=s,
[tK]_N=U, and 0≤K≤F(r−1), so (1) realizes the exact chosen data.

## 2. Upper bound

Suppose first 1≤a≤h. For fixed u, a summand in (1) can be +1
only if v<a or v≥h+a, and can be −1 only if a≤v<h+a.
In fact for v<a the pair crosses from v<h to [v−a]_p≥h,
so the difference is nonnegative. For h≤v<h+a the crossing is
reversed, giving a nonpositive difference. On a≤v<h both
indices are in the positive v-block with the first index larger,
so a cutoff gives a nonpositive difference (or both zero).
On h+a≤v<p both indices are in the negative v-block with
the first index larger, giving a nonnegative difference.
Since v_m takes every residue modulo p exactly once, there
are h+1 possible positive slots and h possible negative slots.
If a>h, interchange the two terms in every summand and apply the
same argument to v'=[v−a]_p and a'=p−a. Thus the absolute value
is at most h+1 for all r and K.

## 3. Lower bound for p=6b+1, b≥1

Take
```
h=3b, a=2b+1, d=4b+1, w=(ℓd−1)/2,
C=(ℓ+1)/2, D=q−Cp>0,
u_0=2bC, v_0=0, s=2bq.
```
Here 2pw≡a (mod q), so w≠0 modulo q, and we have 0<w<q.
Also 3d=2p+1, 3w=q+C, and −ha≡d (mod p).
Writing m=3k+j gives the following canonical coordinates:
```
 j      k range         u                               v
 0       0..2b          (2b−k)C                         k
 1       0..2b−1        q−w+(2b−k)C                     4b+1+k
 2       0..2b−1        2bℓ−1+(2b−k)C                    a+k .
```
For clarity, in row 0 the largest u is 2bC≤ρ, and row 1 has
u<q because w>2bC and u≥q−w+C=ρ+bℓ+1>ρ. In row 2 the
largest u is 3bℓ+b−1<q, and whenever k≥b−1 its u is ≤ρ:
at k=b−1 the difference u−ρ is
1−(b+1)(ℓ−1)/2≤0.

* Row 0: v<a, u≤ρ, so only the first term can be nonzero.
  Its positive index is 2bCp+kD, maximized at k=2b with
  value s. All 2b+1 summands are +1.
* Row 1: u>ρ. The first (negative) binary index is
  I(k)=p(q−w+2bC)−2bq+kD and is always above s, because
  `I(0)−s=(2b+1)(ℓp+6b−3)/2>0`.
  In the second term v−a=2b+k, so a negative binary entry
  occurs exactly when k≥b. Its index is I(k)−aq, always
  below s in that range, because
  `s−(I(2b−1)−aq)=q−a>0`.
  Thus exactly b summands are +1, and the others vanish.
* Row 2: v−a=k<h. If u≤ρ, any nonzero entry in either
  term has index at least
  `p(2bℓ−1+2bC)+kD>s`,
  since the difference at k=0 is p(2bC−1)+4b>0.
  If u>ρ, then k<b−1 and both v=a+k and v−a are
  below h, so both entries are zero independently of cutoff.

The sum is (2b+1)+b=h+1. The data have s≥0 and s<F
because I(0) is a genuine binary index at most F and exceeds s.

## 4. Lower bound for p=6b−1, b≥2

Take
```
h=3b−1, a=2b−1, d=4b−1, w=(ℓd−1)/2,
B=(ℓ−1)/2, C=(ℓ+1)/2, D=q−Bp>0,
u_0=4bℓ−1, v_0=0, s=u_0p−aq.
```
Again 2pw≡a (mod q) and 0<w<q. Moreover 3d=2p−1,
3w=q−B, and −ha≡d (mod p). The canonical coordinates are
```
 j      k range           u                   v
 0       0..2b−1          u_0+kB              [−k]_p
 1       0..2b−1          2bℓ+(k+1)B          4b−1−k
 2       0..2b−2          ℓ+kB                a−k .
```
Indeed ρ=3bℓ−2. All u in row 0 exceed ρ, and are less
than q because `q−u_0−(2b−1)B=(2b−1)C−1>0`.
Row 1 has maximum u=3bℓ−b≤ρ. Row 2 has maximum
u=bℓ−b+1≤ρ. Both of these latter rows have positive u.

* Row 0, k=0: v=0 and [v−a]_p=p−a≥h. Thus only the
  second term is a (negative) binary entry, of index s,
  giving +1. For k≥1 the first entry is negative, of
  index I(k)=u_0p−kD>s, since
  `I(2b−1)−s=(2b−1)Bp>0`.
  The second entry is negative precisely for k≤b+1,
  when its index I(k)−aq=s−kD≤s. Hence row 0 gives
  exactly 1+(b+1) positive summands.
* Row 1: v≥a and v−a=2b−k<h. Every nonzero binary
  entry in either term has index at least
  `(u_0−w)p+2bq−kD`.
  At k=2b−1 this bound exceeds s by
  `−wp+2bq+(2b−1)Bp>0`,
  because 2bq−wp=Cp−4b>0. The row gives zero.
* Row 2: the first positive entry has index J(k)=(u_0−2w)p+aq−kD,
  and all these indices are below s since
  `s−J(0)=2(wp−aq)=2Bp+4a>0`.
  For k=0 the second term is also positive with smaller
  index, so the difference vanishes. For k≥1 the second
  v-coordinate is p−k≥h, giving zero there and hence +1
  in the difference. This yields 2b−2 positive summands.

The sum is 1+(b+1)+(2b−2)=3b=h+1. Here
s=((2b+1)ℓ−1)p+2a>0 and s<F since I(2b−1) is a genuine
binary index at most F and exceeds s.

## 5. Small primes p=3,5

The following simpler data work for any ℓ≥h+1, in particular
for all ℓ≥3 when p=3 or 5. Set
```
a=1, w=(ℓ+1)/2, u_0=ℓ, v_0=h,
s=ℓp+(h−1)q−(p+2).
```
For m=0, u_0≤ρ, v_0=h; the only possible entry is the
second, with positive index ℓp+(h−1)q>s.
At m=1, u=ℓ−w≤ρ and v=0. The first positive index
p(ℓ−w) is at most s, since the difference is
(h−1)q+(w−1)p−2>0. So this contributes +1.
For 2≤m≤2h, u=q+ℓ−mw>ρ: this expression is between
ρ+ℓ−h and q−1 inclusive. At odd m=2j+1≥3, v=j and
v−1=j−1 are below h, giving zero. At even m=2j,
1≤j≤h, we have v=h+j and both entries are negative.
The first index is I_j=ℓp+hq−j(p+2), the second I_j−q.
Thus I_j−q≤s=I_1−q<I_h≤I_j: the strict inequality uses
q>(h−1)(p+2), which follows from ℓ≥h+1. Each even m≥2
gives +1, so the total is h+1. Once again s≥0 by the
m=1 entry and s<F by the genuine binary index I_h>s.

The upper and lower bounds agree, completing the proof.
