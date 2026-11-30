# Infinitely many exceptions to Sun's binary norm-plus-powers conjecture

**Claim refuted.** Every integer n≥4 is x²+2y²+2ᵃ+3·2ᵇ for nonnegative integers x,y,a,b (Zhi-Wei Sun's OEIS A302985/A302983 statement).

**Theorem.** Given B>0, for all sufficiently large real X there is a residue class modulo an integer M≤exp(O_B(log X/(log log X)^B)) such that every positive n≤X in this class is an exception. In particular, the interval [X/2,X] contains at least X exp(−O_B(log X/(log log X)^B)) exceptions. This is an unconditional existence and multiplicity result, not a printed numerical counterexample. Here and below log is natural.

### 1. An abundant supply of multiplicative-order reciprocals

Call an odd prime p inert if (−2/p)=−1, i.e. p≡5 or 7 modulo 8. Write d_p=ord_p(2), I_p=(p−1)/d_p. Then

    lim_{z→∞} (1/log log z) · Σ_{p≤z, p inert} 1/d_p = +∞.             (1)

In fact, fix an odd integer k. Put F=Q(ζ_k), K=F(2^{1/k}), E=Q(√−2). The field K is Galois over Q, being the splitting field of T^k−2. The Galois group of K/F embeds in the group of k-th roots of unity, so [K:F] divides k and is odd. The field F is unramified at 2, whereas E is ramified there, so E is not contained in F. If E were contained in K, then FE/F would give a quadratic subextension of the odd-degree extension K/F. Thus E∩K=Q and Gal(KE/Q)=Gal(K/Q)×Gal(E/Q). Chebotarev's density theorem applied to the singleton conjugacy class (identity, nonidentity) gives a set S_k of primes of natural density

    δ_k=1/(2[K:Q]) ≥ 1/(2k φ(k)).

Apart from finitely many ramified primes, each p in S_k is inert, p≡1 mod k, and 2 is a k-th power modulo p; hence k|I_p. Partial summation of the prime counting asymptotic yields Σ_{p≤z,p∈S_k}1/p=(δ_k+o(1))log log z. For any fixed integer H and all inert primes, I_p=Σ_{k|I_p}φ(k). Adding the estimates for odd k≤H first (their overlap is intentional, permitted by this identity) gives

    liminf_{z→∞} Σ_{p≤z, inert} 1/d_p / log log z
        ≥ Σ_{odd k≤H} φ(k)δ_k ≥ (1/2)Σ_{odd k≤H}1/k.

Let H tend to infinity. This proves (1). No uniform estimate for varying number fields, GRH or Artin-type conjecture is used.

### 2. Restrict the representation to six one-parameter sequences

Impose n≡5 (mod 8). The residues of x²+2y² modulo 8 are {0,1,2,3,4,6}. If a,b≥3, subtracting 2ᵃ+3·2ᵇ leaves residue 5 and is impossible. So a representation necessarily has a shift in one of the six sequences

    f(k)=c+h·2ᵏ,
    (c,h)∈{(1,3),(2,3),(4,3),(3,1),(6,1),(12,1)}.

For n≤X it is sufficient to treat integers 0≤k≤L=ceil(log₂ X), since each shift exceeds X for k>L. The lists may overlap harmlessly. For inert p an integer of valuation exactly one at p cannot equal x²+2y²: divisibility of that form by p forces both coordinates divisible by p and hence valuation at least two. The integer zero is also not congruent to p times a unit modulo p².

### 3. Cover nearly all exponents, and patch the remainder

Let z=log X/(log log X)^B. For each inert p≤z, independently pick a uniformly random one of the six labelled sequences f_p, and choose a uniformly random index t_p from 0,...,d_p−1. Set n≡f_p(t_p) mod p, and independently choose one of the p lifts of this residue modulo p² uniformly. For a fixed target (f,k), the probability that p is assigned to f, chooses its exponent residue, and certifies v_p(n−f(k))=1 is exactly

    (1/(6d_p))(1−1/p).

The coefficient h is a unit at every inert p and 2 has order d_p, so the root index is unique modulo d_p. All targets failing to receive such a certificate are called uncovered; ignoring possible accidental coverage by primes assigned other sequences only makes their number larger. Independence across primes and 1−u≤exp(−u) bound the expected number of uncovered targets by

    6(L+1) exp(−Σ_{p≤z, inert}(1−1/p)/(6d_p)).

By (1), for fixed B and sufficiently large z the sum in the exponent is greater than (B+3) log log z (use 1−1/p≥1/2). Thus the expected number is O(log X/(log z)^{B+3})=o(z/log z). Some assignment has no more than that many uncovered targets. The prime number theorem in arithmetic progressions modulo 8 supplies (1/2+o(1))z/log z inert primes between z and 2z. Pick one distinct fresh q per uncovered target (f,k), and impose n≡f(k)+q modulo q². This gives that target its missing exact valuation-one obstruction.

All prescribed moduli (8, the small p², and the large fresh q²) are pairwise coprime. Therefore CRT gives a residue class modulo their product M. The prime number theorem implies log M≤log 8+2Σ_{p≤2z}log p=(4+o(1))z. In the entire class, every one of the finitely many shifts is ruled out modulo a prime square, while pairs a,b≥3 were ruled out modulo 8. Hence no positive n≤X in this class has the conjectured form.

Since M=X^{o(1)}, the interval [X/2,X] contains at least X/(2M)−1 integers in the class; for sufficiently large X this is ≥X/(3M). This concludes the proof. The exponent X^{1−o(1)} is a lower bound on counts, not a claim of positive natural density.

### Effective witness protocol (not a numerical witness)

The proof works using only finite CRT data at each X. To search without prior effective Chebotarev cutoffs, take X through integers tending to infinity, use finite prime sets, and minimize the number of missed targets; this can be done by exhaustive choices, or by conditional expectation since the impact on remaining targets can be counted exactly. Try fresh inert primes for misses. Compute the CRT class and test whether it hits [X/2,X]. Eventually yes by the proof. A certificate can contain one modulus-8 congruence plus one inert prime q per (f,k), independently checked by the exact inequality q²∤n−f(k) and q|n−f(k). Nothing in the analytic proof supplies a practical numerical threshold or an already-computed example.
