# Verification of the three height-seven families

This proves the three equalities asked in Gallot–Moree–Wilms,
[Question 50](https://msp.org/involve/2011/4-4/involve-v4-n4-p02-p.pdf#page=23).
Let p>11 be prime, and suppose that one of q=6p−1,
q=(5p−1)/2 or q=(5p+1)/2 is prime. Then
$$M(p;q)=7.$$
Here M is the maximum, over primes r>q, of the largest absolute
coefficient of Φ_(pqr). This audit supplies the explicit close-prime
coefficients, not just finite tests.

[Second derivation](SECOND-DERIVATION.md) · [Exact large-index example](LARGE-EXAMPLE.txt)

## Coefficient rules

Put N=pq and let the binary coordinates of an exponent in [0,N)
be (u,v), 0≤u<q, 0≤v<p, representing [up+vq]_N. Let R,S be the
unique positive integers R<q, S<p with Rp+Sq=N+1. The binary
coefficient is +1 at u<R,v<S, with exponent up+vq; it is −1 at
u≥R,v≥S, with exponent up+vq−N; elsewhere it is zero. To prove
this, the generating polynomial of the two rectangles is
$$
\left(\sum_{0\le u<R}X^{up}\right)\left(\sum_{0\le v<S}X^{vq}\right)
-X^{-N}\left(\sum_{R\le u<q}X^{up}\right)\left(\sum_{S\le v<p}X^{vq}\right).
$$
The exponents are nonnegative. Multiplying by (1−X^p)(1−X^q)
gives (1−X)(1−X^N), so this is Φ_(pq).

Choose a unit t modulo N, U modulo N, and integer T≥0. Take
r>N prime with r^(-1)≡t (mod N), which exists by Dirichlet, and
K=Tr+[r(U−T)]_N. For 0≤m<p let the coordinates of [U−tm]_N be
(u_m,v_m). Put A_T(u,v) equal to its binary coefficient if its
canonical exponent is ≤T, and zero otherwise. Then the
coefficient of X^K in Φ_(pqr) is precisely
$$
\sum_{m=0}^{p-1}\bigl(A_T(u_m,v_m)-A_T(u_m,[v_m-a]_p)\bigr),
\qquad a=[t]_p.
$$
Indeed Φ_(pqr)(X)=Φ_(pq)(X^r)/Φ_(pq)(X); the inverse binary series
is periodic, with +1 at residues m and −1 at m+q, for 0≤m<p.
The cutoff on the binary exponent is floor(K/r)=T. Each such
exponent is less than N, and K−ri has least residue m or m+q,
so feasibility requires exactly ri≤K. The coordinate formulas
when U=[u₀p+v₀q]_N and t≡a mod p, t≡pw mod q are
u_m=[u₀−wm]_q and v_m=[v₀−(q^(-1) mod p)am]_p.

For q=6p−1, (R,S)=(6,p−1); for q=(5p−1)/2,
(R,S)=(5,p−2); for q=(5p+1)/2, (R,S)=(q−5,2).
Both coordinate lists have distinct entries because t is a unit
and p<q, and the shifted v-list is also distinct. Thus each list
has at most 6 positive and 1 negative entries in the first family,
at most 5 positive and 2 negative in the second, and at most 2
positive and 5 negative in the third. The difference of two lists
is in [−7,7] for any cutoff. We now attain +7 in all cases.

## Family 1: q=6p−1

Set a=(p+1)/2, w=(q−1)/2, u₀=0, v₀=a−7,
T=5p+(a−2)q. Here q^(-1)≡−1 (mod p), so v_m=[v₀+am]_p.
The six eligible positive u-values 0…5 occur only at
m=0,2,…,10, where u=m/2 and v=a−7+m/2. All six original
exponents are ≤T. The shifted v-values are p−7,…,p−2,
so their positive exponents are ≥(p−7)q>T:
the difference is ((p−1)/2−5)q−5p>0 since p≥13.
The only first-list negative candidate has m=11, v=p−1,
u=(q+11)/2. Its exponent (q+11)p/2−q is above T by (q+p)/2.
The only second-list negative candidate has m=12, u=6 and
shifted v=p−1. Its exponent is 6p−q=1, and is kept.
Thus the difference is 6−(−1)=7.

## Family 2: q=(5p−1)/2, p≥23

Set a=(p−1)/2, w=1, u₀=4, v₀=a−3. The step in v is −1,
as q^(-1)≡−2 (mod p). Here m=0,…,4 give the only low u
coordinates, with both v-values below p−2. The largest first
positive exponent is P=4p+v₀q; the smallest second
positive is V=(v₀+a−3)q. The first two negative exponents
in decreasing order (at m=v₀+1,v₀+2) are
$$N_1=(q+3-v_0)p-q,qquad N_2=(q+2-v_0)p-2q.$$
The two shifted negatives occur at m=p−2,p−1; their exponents
are N₁'=N₁−(a+1)p and N₂'=N₁'−p−q.
All these negative candidates have u≥5.
Choose T=max(P,N₁'). This includes five first positives and
two second negatives, and no others, since T<min(N₂,V).
In detail,
$$
\begin{aligned}
N_2-P&=pq-(v_0+2)(p+q)=(3p^2+20p-3)/4>0,\\
N_2-N_1'&=ap-q>0,\\
V-P&=(a-3)q-4p>0,\\
V-N_1'&=p^2-21p+3>0.
\end{aligned}
$$
The first expression follows by q=(5p−1)/2 and v₀+2=(p−3)/2;
the other margins are positive for p≥23.

## Family 3: q=(5p+1)/2, p≥23

Set a=(p+1)/2, w=1, u₀=q−1, v₀=p−1. Again the step in v
is −1, since q^(-1)≡2 (mod p). The five high u-values occur
at m=0,…,4. The first-list negative indices there are
J_m=(q−1−m)p−(1+m)q, and their shifted negatives are J_m−aq.
The two first positives have indices P₀=(q−p)p and
P₁=P₀+p+q, at m=p−1,p−2. The two shifted positives are
P₀+ap,P₁+ap, at m=p−1−a,p−2−a, where u<q−5.
These lists exhaust both rectangles.
Choose T=max(J₀−aq,P₁). This includes all five second
negatives and both first positives; the other terms have
indices above cutoff because T<min(J₄,P₀+ap). In detail,
$$
\begin{aligned}
J_4-P_1&=p^2-21p-3>0,\\
J_4-(J_0-aq)&=(a-4)q-4p>0,\\
P_0+ap-P_1&=(a-1)p-q>0,\\
P_0+ap-(J_0-aq)&=(a+1)q-(p-1-a)p>0.
\end{aligned}
$$
The last inequality follows from q>p and p−1−a=a−2.

## Remaining prime pairs

The sole eligible smaller pairs in the half-size families are
(p,q)=(17,43) in family 3 and (19,47) in family 2. Use
(a,w,u₀,v₀,T)=(9,1,1,1,284) and (9,1,6,8,358), respectively.
For (17,43) the first list retains positive exponents 0,60; the
second retains negative exponents 44,104,164,224,284. For (19,47)
the first list retains positive exponents 94,160,226,292,358; the
second retains negative exponents 1,67. The included verifier also
gives explicit primes r and directly extracts the coefficients by
the full ternary product, independently of the rectangle formula.
Thus all three cases attain the upper bound.

## Uniform extension of the first family

For any even L≥2 and prime p≥2L+1 with prime q=Lp−1,
the same construction proves M(p;q)=L+1. The support
rectangles now have (R,S)=(L,p−1), giving the upper bound L+1.
Take a=(p+1)/2, w=(q−1)/2, u₀=0, v₀=a−L−1 and
T=(L−1)p+(a−2)q. The first positive slots m=0,2,…,2L−2
lie at exponents ≤T and the shifted positive slots have
exponents at least (p−L−1)q>T, since
(p−L−1)q−T=((p−1)/2−L+1)q−(L−1)p>0.
The first negative at m=2L−1 exceeds T by (q+p)/2, while
the shifted negative at m=2L is at exponent Lp−q=1.
This generalization does not require the half-size families.
