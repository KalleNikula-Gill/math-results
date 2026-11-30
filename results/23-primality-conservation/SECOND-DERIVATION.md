# Prime fourth-power conservation: full proof of A126769

**Result.** For every integer n≥5 relatively prime to 6, there is a
representation n=∑ k_i² with at least two positive terms, at least
one k_i≥2, and with ∑ k_i⁴ prime. Conversely these conditions on n
are necessary. In particular the conjecture for all primes q>3
holds. No bounded-length claim is made.

### Reduction to the same residue class

Put B(n)=n+12⌊n/4⌋. A prime p≡n mod12 in n<p≤B(n) gives
1≤k=(p−n)/12≤⌊n/4⌋. Take k copies of 2 and n−4k copies of 1:
their squared sum is 4k+(n−4k)=n and their fourth-power sum is
16k+(n−4k)=n+12k=p. In the admissible range n is odd, so
n−4k≥1, giving at least two terms and genuine nontriviality.

### Large n

Write θ(x;m,a)=∑_{p≤x, p≡a mod m} log p. The unconditional
bound of M. A. Bennett, G. Martin, K. O'Bryant, and A. Rechnitzer,
*Explicit bounds for primes in arithmetic progressions*,
Illinois Journal of Mathematics, available as arXiv:1802.00085,
gives
```
|θ(x;m,a) − x/φ(m)| < x/(160 log x)
```
for 3≤m≤10^5, gcd(a,m)=1 and x≥8·10^9.
For m=12, φ(m)=4. At n≥8·10^9, apply this at n and 2n
with a=n mod12. Since both logarithms exceed 1,
```
θ(2n;12,a)−θ(n;12,a) > n/4−3n/160 > 0.
```
Thus one such prime exists in (n,2n]. Also B(n)≥4n−9≥2n
for n≥5. This covers the entire large range.

### Small n, finite exact certificate

For each admissible residue a modulo 12, choose a chain of primes
starting at its smallest n≥5 and reaching 8·10^9. Consecutive
chain members s<t satisfy t≤B(s). Then every n of that residue
with s≤n<t has n<t≤B(s)≤B(n), and p=t works. A finite chain thus
covers every intervening integer, without needing a sieve of all
intervening primes.

The printed certificate chain_8e9.out gives the four chains. Each
entry is checked by deterministic trial division up to integer
square root, and every inequality, shared residue, start and
endpoint is checked by chain.py. This is a reproducible, finite
integer check with no probabilistic primality assumptions. The
stronger chain_12.out reaches 10^12 by the very same method.

### Necessity and strengthened characterization

Each j⁴−j²=j²(j−1)(j+1) is divisible by 12: one of the
three consecutive integers is divisible by 3, and the factor
j² is divisible by 4 for even j while one of j−1,j+1 is so
for odd j. Thus any candidate fourth-power prime is ≡n
mod12. If gcd(n,6)>1, this prime, which is >3 by the required
nontriviality, would be divisible by 2 or 3. Finally at least
two positive terms with one ≥2 require squared sum ≥5.
These observations give the stated exact characterization.
