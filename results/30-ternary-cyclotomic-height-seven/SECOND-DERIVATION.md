# Answer to Gallot–Moree–Wilms Question 50: all three heights are 7

**Theorem.** Let p>11 be prime. For each prime q of the forms
6p−1, (5p−1)/2, or (5p+1)/2, the maximum of the height of
the ternary cyclotomic polynomial Φ_{pqr}, over primes r>q, is 7.

The proof uses explicit coefficient-exponent data, with no large-p
restriction. Dirichlet's theorem on primes in arithmetic progressions
is used to realize each set of data.

## Coefficient rule

Write N=pq, F=(p−1)(q−1), and select ρ and h by
(ρ+1)p+hq=N+1 with 1≤h<p and 0≤ρ<q. Thus h is the inverse
of q modulo p. In coordinates (u,v) with 0≤u<q, 0≤v<p,
the binary index is [up+vq]_N, with brackets denoting the least
nonnegative residue. The binary coefficient equals +1 for u≤ρ
and v<h, at index up+vq; it equals −1 for u>ρ and v≥h,
at index up+(v−p)q; it is zero otherwise. Indeed the corresponding
positive and negative rectangles give geometric sums, and multiplying
their difference by (1−X^p)(1−X^q) gives
(1−X)(1−X^N), using (ρ+1)p+hq=N+1.

At a nonnegative threshold T write B(u,v) for the binary
coefficient at that index if the index is at most T, and 0
otherwise. For a prime r>q, let t=[r^(−1)]_N and let (u₀,v₀)
be the coordinates of [tK]_N for a coefficient exponent K.
With a=[t]_p, w=[p^(−1)t]_q, and T=floor(K/r), the coefficient is
```
Σ_{m=0}^{p−1} (B(u_m,v_m)−B(u_m,[v_m−a]_p)),
u_m=[u₀−wm]_q, v_m=[v₀−ham]_p.                 (1)
```
For completeness, Φ_{pqr}(X)=Φ_{pq}(X^r)/Φ_{pq}(X) and
the reciprocal of Φ_{pq} is
(Σ_{m=0}^{p−1}(X^m−X^{m+q}))Σ_{j≥0}X^{jN}.
For each term indexed by m and η∈{0,1}, the binary index must
be i=[t(K−m−ηq)]_N. If ri≤K then K−ri is nonnegative of
canonical residue m+ηq, which guarantees a contributing term.
This proves (1).

Conversely any data with 1≤a<p, 1≤w<q, coordinates u₀,v₀
and integer threshold 0≤T<F are realized. Choose t≡a (mod p)
and t≡pw (mod q). It is a unit, so Dirichlet supplies a
prime r>N+F whose inverse realizes t. Put U=[u₀p+v₀q]_N
and K=Tr+[r(U−T)]_N. Then floor(K/r)=T, [tK]_N=U,
and K≤F(r−1).

## Upper bound for all three forms

The two lists in (1) share u with each other. Both u_m and v_m
are injective in m: the step sizes are units in their respective
moduli and p<q. Each of the two v-coordinate lists is a permutation
modulo p.

If dq=Lp−1 with (L,d)=(6,1) or (5,2), then h=p−d,
ρ=L−1. The positive rectangle has just L possible u values,
while the negative rectangle has just d possible v values.
There are at most L positive entries in either list and at most
d negative entries. Hence the difference of their sums has
absolute value at most L+d=7.

If 2q=5p+1, then h=2, ρ=q−6. The positive rectangle has
2 possible v values and the negative rectangle has 5 possible
u values, giving the same bound.

## Lower bound when q=6p−1

Here h=p−1 and ρ=5. Choose
```
a=(p+1)/2, w=(q−1)/2, u₀=0, v₀=a−7,
T=5p+(a−2)q.
```
The six small u-values 0,…,5 occur exactly at m=2j for
0≤j≤5, since −2w≡1 (mod q). At these m, v=a−7+j,
so all first positive entries are kept, with the largest index
equal to T. The shifted v-coordinates are p−7+j, giving
positive entries above T: their smallest possible index is at
least (p−7)q, and
(p−7)q−T=((p−11)/2)q−5p>0 for p≥13.

As −ha≡a (mod p), the first list has its only possible negative
entry at m=11, where v=p−1 and u=(q+11)/2. Its index is
above T by (p+q)/2. The second list has its only possible
negative entry at m=12, where v=a−1 and u=6, giving negative
index 6p−q=1. It is kept. Thus (1) gives 6+1=7.
The excluded first negative exponent shows T<F.

## Lower bound when 2q=5p−1

Assume p≥23 here. Then h=p−2, ρ=4. Set
```
a=(p−1)/2, w=1, u₀=4, v₀=a−3.
```
We have −ha≡−1 (mod p). Thus u_m=[4−m]_q and
v_m=[v₀−m]_p. The only u≤4 are m=0,…,4, with v₀−m≥0.
All five first positive exponents are at most P=4p+v₀q.
Their shifted coordinates satisfy v'=v+a+1<h, and all their
shifted positive exponents are at least H=(v₀+a−3)q.

For v=p−j with j=1,2, the first list reaches that v at
m=v₀+j. These are both above 4, so both negative entries
exist, at indices
  N_j=(q+4−v₀−j)p−jq .
The corresponding negative entries of the second list occur at
m=p−3+j, higher by p−a=a+1. Their indices are
N'_j=N_j−(a+1)p. These are all the potential entries.

Set T=max(P,N'_1). This keeps all five first positives and
both second negatives. It excludes all other entries because
`max(P,N'_1)<min(H,N_2)`, as follows. First,
H−P=(a−3)q−4p>0 and N_2−N'_1=ap−q>0.
For the cross inequalities, write X=pq/(p+q).
Then P<N_2 iff v₀+2<X, and N'_1<H iff X<v₀+a−2.
Both hold since
```
v₀+2=a−1<p/2<X<5p/7<p−6=v₀+a−2.
```
Thus (1) gives 5+2=7, and 0≤T<F follows from P≥0 and T<N_2.

## Lower bound when 2q=5p+1

Assume p≥23 here. Then h=2, ρ=q−6. Set
```
a=(p+1)/2, w=1, u₀=q−1, v₀=p−1.
```
Again −ha≡−1 (mod p). Now u_m=q−1−m, v_m=v₀−m
throughout, with no wrap. The five high u values occur at
m=0,…,4. Both corresponding v-coordinates v and v−a are
at least 2. Their first negative exponents are
  J_m=(q−1−m)p+(v₀−m−p)q ,
decreasing in steps of p+q. Their second negative exponents
are J_m−aq. Thus the second negatives are all kept if
T≥J_0−aq and the first are all excluded if T<J_4.

At v=y∈{0,1}, the first list reaches that v at m=v₀−y,
and the second at m=v₀−a−y. All these exceed 4, so
all four positive entries exist. The first exponents are
P_0=(q−1−v₀)p and P_1=P_0+p+q; the second are
P_0+ap and P_1+ap.

Set T=max(J_0−aq,P_1). The desired exclusions follow from
`max(J_0−aq,P_1)<min(J_4,P_0+ap)`. Within the two types,
J_4−(J_0−aq)=aq−4(p+q)>0, and P_0+ap−P_1=ap−p−q>0.
For the cross inequalities, writing X=pq/(p+q) again,
P_1<J_4 is equivalent to X<v₀−5, while
J_0−aq<P_0+ap is equivalent to v₀−a<X. We have
v₀−a=(p−3)/2<p/2<X and X<p−6=v₀−5, the latter
equivalent to p²>6(p+q)=21p+3. Thus (1) gives 5+2=7.
We have 0≤T<F because P_1≥0 and T<J_4.

## Small cases of the 5p forms

For p=13,17,19, the only prime q among (5p±1)/2 are
43 for p=17 and 47 for p=19. The compact table gives exact
data, with lists of all indices in the relevant binary rectangle.
The vertical division indicates kept | excluded at threshold T.
Each kept first positive or second negative contributes +1;
each other entry in the table is excluded.

| (p,q) | (a,w,u₀,v₀,T) | first positive | first negative | second positive | second negative |
|-------|----------------|----------------|----------------|-----------------|-----------------|
| (17,43) | (9,1,1,1,284) | 0,60 \| – | – \| 431,491,551,611,671 | – \| 595,655 | 44,104,164,224,284 \| – |
| (19,47) | (9,1,6,8,358) | 94,160,226,292,358 \| – | – \| 723,789 | – \| 564,630,696,762,828 | 1,67 \| – |

These are also direct witnesses with primes r and coefficient
exponents K: (p,q,r,K)=(17,43,7907,2245633) and
(19,47,14951,5352460). All cases attain the matching upper
bound, so the joint assertion is proved.
