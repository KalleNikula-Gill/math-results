# Independent spectral proof for the floor Pisot sequence T(2,5)

**Theorem.** If a_0=2, a_1=5 and a_{n+2}=floor(a_{n+1}²/a_n), then
a_n=3a_{n−1}−2a_{n−2}+a_{n−3}−a_{n−6} for every n≥6.

Take b_0,…,b_5=2,5,12,28,65,150, obtained from the floor rule, and
define b by the claimed linear recurrence thereafter. Its
characteristic polynomial is Q(X)=(X−1)P(X), with
P(X)=X⁵−2X⁴−X²−X−1. Its rational generating function is

    ∑ b_n z^n = (2−z+z²−z⁵) / [(1−z)(1−2z−z³−z⁴−z⁵)].

The finite checks used below are in spectral_verify.py and use
only exact integer or rational arithmetic.

## Certify the roots

Use the five disjoint Gaussian rational discs of radius r=1/100
centered at 2305/1000, (−501±458i)/1000 and (348±905i)/1000.
For each center c write P(c+w)=∑ P_k w^k.
Let norm_1(z)=|Re(z)|+|Im(z)|. The exact check (conjugate discs
have equal values) verifies

    norm_1(P_0)+∑_{k=2}^5 norm_1(P_k) r^k
          < max(|Re(P_1)|,|Im(P_1)|)r.

By Rouché each contains one root, counted with multiplicity.
This accounts for all five roots; each is simple. The real-centered
disc has its unique root α real by conjugation; 2<α<7/3.
The other four roots have modulus <49/50, because their centers
have modulus <97/100. Distances between any two centers (also
including the unit root 1) exceed 1/2+2r. Thus distinct roots
of Q have pairwise distance >1/2.

## Bound the tail and the floor test

Partial fractions give

    b_n = A α^n − 1/4 + e_n,

where each root λ of Q contributes coefficient
(2λ⁵−λ⁴+λ³−1)/Q'(λ) times λ^n. For the unit root this is
1/P(1)=−1/4. For each nonreal root, numerator magnitude
is at most 5 and |Q'(λ)|>2^{-5}, hence coefficient magnitude
<160. Consequently |e_n|≤640(49/50)^n<1/100 for n≥600.
The last comparison is an exact integer-power comparison.

Also A>1/4: at α the numerator exceeds 55 and Q'(α)>0
(conjugate pairs and positive α−1), while
Q'(α)=(α−1)(5α⁴−8α³−2α−1)<(4/3)5(7/3)^4<220.
Thus M=Aα^n≥4 for n≥600.

Write d_j=−1/4+e_j, so |d_j|<13/50 as soon as j≥600.
For n≥600 the exact determinant identity is

    D_n = b_{n+1}²−b_n b_{n+2}
        = M[(α−1)²/4+2α e_{n+1}−e_{n+2}−α² e_n]
          + d_{n+1}²−d_n d_{n+2}.

The bracket lies strictly between 5/36 and 5/9 because
1/4<(α−1)²/4<4/9, and the other terms have absolute sum
at most (α+1)²/100<1/9. The final residual is less than
169/1250 in absolute value. Therefore D_n>0 since
M≥4 and 4·(5/36)>169/1250. Also b_n=M+d_n and
b_n−D_n>M·(4/9)−13/50−169/1250>0. This gives
0≤D_n<b_n at every n≥600, with b_n positive.

Exact recurrence arithmetic gives 0≤D_n<b_n for all
0≤n<600 (including positivity). These inequalities are
precisely b_{n+2}=floor(b_{n+1}²/b_n). The initial pair
agrees with the prescribed floor sequence, so induction
gives b=a at every index. QED.

Replay: python spectral_verify.py.

## Minimality

With Q as above and N(X)=2X⁵−X⁴+X³−1, direct expansion gives

    (2X⁴+X³+2X²−1)Q + (−X⁵+2X⁴+2X²−2)N = 1.

Thus the generating function has no denominator cancellation and the linear recurrence has minimal order six over the rationals.
