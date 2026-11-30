# Infinitely many prime counterexamples to Sun A301534

Sun's conjecture is that every prime P>7 with P≡7 modulo 12 equals u²+3v²+15·2ᵉ for nonnegative integers u,v,e. It is false. In fact if C,A are absolute Linnik constants such that every reduced progression modulo M has a prime ≤C M^A, then for all sufficiently large X there are at least

    X^(1/A) exp(−O(log X/(log log X)^2))

counterexample primes P≤X. The asymptotic argument is unconditional. A numerical prime is not required by, or inferred merely from, this proof.

## 1. Inert primes and multiplicative orders

Let S be the set of odd primes q≡2 modulo 3, excluding 5. For such q, the Legendre symbol (−3/q)=(q/3)=−1. Therefore q|u²+3v² forces q|u and q|v, by reducing the quotient u/v if v is nonzero modulo q. A residual integer of exact q-adic valuation one cannot be a value of the norm form (including zero).

Write d_q=ord_q(2) and I_q=(q−1)/d_q. We claim

    (1/log log z) Σ_{q∈S, q≤z} 1/d_q  → ∞.             (1)

For each fixed k coprime to 6, let K=Q(ζ_k,2^(1/k)) and E=Q(√−3). The field K is the splitting field of T^k−2 over Q. Over F=Q(ζ_k), its Galois group injects into the k-th roots of unity, so [K:F] divides odd k. The field F is unramified at 3 because 3 does not divide k, whereas E is ramified at 3. Hence E cannot be contained in K: if it were, EF/F would be a quadratic subextension of the odd-degree extension K/F. Since E is quadratic, K∩E=Q. Chebotarev applied to the singleton (identity on K, nontrivial on E) in their product Galois group gives a set of primes of density

    δ_k = 1/(2[K:Q]) ≥ 1/(2k φ(k)).

Outside finitely many primes, primes in this set belong to S, satisfy q≡1 modulo k, and admit 2 as a k-th power modulo q. In the cyclic multiplicative group this implies k|I_q. A Chebotarev prime-counting asymptotic and partial summation give reciprocal-prime sum (δ_k+o(1)) log log z in this set. Now I_q=Σ_{k|I_q}φ(k) and 1/d_q=I_q/(q−1)≥I_q/q. For every fixed H, summing over k≤H coprime to 6 yields

    liminf_{z→∞} [(Σ_{q∈S,q≤z}1/d_q)/log log z]
        ≥ Σ_{k≤H, gcd(k,6)=1}φ(k)δ_k ≥ ½ Σ_{k≤H,gcd(k,6)=1}1/k.

The last harmonic sum diverges with H, proving (1); no growing-field uniformity or GRH is used.

## 2. Build a reduced class excluding every shift through X

For sufficiently large X put z=log X/(log log X)^2 and L=ceil(log₂ X). Consider all L+1 exponents 0,...,L, a harmless superset of exponents whose shifts 15·2ᵉ could occur below X.

For every q∈S, q≤z, independently choose t modulo d_q uniformly and impose P≡15·2ᵗ modulo q; then independently choose one of the q lifts modulo q² uniformly. For a fixed e, the probability this prime certifies v_q(P−15·2ᵉ)=1 is

    (1−1/q)/d_q.

Indeed the shifts are units modulo q because q∤30, and the root label t is unique modulo d_q. Conditional on the correct t, exactly one of the q lifts is bad (valuation at least two). Thus the expected number of uncovered exponents is at most

    (L+1) exp(−Σ_{q∈S,q≤z}(1−1/q)/d_q).

By (1) this is O(log X/(log z)^10)=o(z/log z). Use an assignment with no more misses, or greedily maximize exactly blocked remaining targets over the available lifts at each prime, which does at least as well as the average and gives the same product bound. The prime number theorem in the class 2 mod 3 provides (1/2+o(1))z/log z fresh usable primes in (z,2z]. Give each uncovered exponent e a distinct such prime q and impose P≡15·2ᵉ+q modulo q². This certifies valuation exactly one on that label.

Also impose P≡7 modulo 12. All moduli are pairwise coprime. CRT yields a class a modulo M, with gcd(a,M)=1: the shift is nonzero modulo each chosen prime q and 7 is a unit modulo 12. Its modulus satisfies log M≤log12+2Σ_{q≤2z}log q=(4+o(1))z. Every prime P∈[8,X] of this class is a counterexample, because any admissible exponent is in the covered range and its residual has an exact odd valuation at one inert prime.

## 3. The class contains arbitrarily many counterexample primes

Use Linnik's theorem (in any fixed absolute-exponent form), with constants C,A>0 such that the least prime of any reduced progression modulo m is at most C m^A for m≥2. For sufficiently large X choose a prime r between Y/2 and Y, with Y=(X/C)^(1/A)/(2M). Bertrand's theorem ensures such a prime (allowing harmless constant-factor rounding). Since log M=O(z)=o(log X), r>2z and gcd(r,M)=1. For each of the r−1 nonzero classes b modulo r, use CRT to combine P≡a mod M and P≡b mod r. This is reduced, and Linnik supplies a prime P≤C(Mr)^A≤X. These primes are distinct because their residues modulo r are distinct. At most one is the sole small prime in the class 7 mod 12 (namely 7). All others are counterexamples. This proves the count lower bound and hence the full disproof and infinitely many counterexamples.

One can instead reserve a fresh q₀ in (z,2z] prior to patching, prescribe an invertible residue r₀≥q₀²/2 modulo q₀², and apply Linnik once; this ensures any resulting P tends to infinity as z grows. The quantitative counting argument above avoids even that extra auxiliary condition.
