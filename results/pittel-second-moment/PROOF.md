# Disproof of Pittel's near-balanced second-moment conjecture

Source: Boris Pittel, *On likely solutions of the stable matching problem with unequal numbers of men and women*, arXiv:1701.08900, printed p. 7. We show for d=floor(n^(3/4)) and L=log((n+d)/d) that E[S²]/(E[S])² ≥ c n/(dL) → ∞, where S counts all stable matchings. Proof below does not use the first-moment theorem.

## Uniform preference model and first-moment upper bound

Assign every smaller-side agent i and larger-side agent j independent uniform [0,1] pair scores U_ij,V_ij; smaller score means preferred. This gives independent uniform complete rankings. Let N=n+d, choose M0 matching i to woman i for i=1..n, and P1=P(M0 stable). Every stable matching matches each smaller agent, since otherwise an unmatched agent remains on the larger side and the two would block. Hence E[S]=(N! / d!) P1.

Condition on b_i=U_ii and t_j=V_jj (j≤n). For fixed b, stability of M0 has conditional probability averaged over t equal to
  prod_i (1-b_i)^d * prod_{j≤n} ∫_0^1 prod_{i≠j}(1-b_i t) dt.
Write B=sum_i b_i, G=1-e^(-B), J0=G/B. Each integral is at most ∫_0^1 exp(-(B-b_j)t)dt. If B≥2, then b_j/B≤1/2 and this is at most J0/(1-b_j/B); the product of correction factors is at most exp(2 sum b_j/B)=e². If B<2 bound each correction by exp(b_j), for the same product bound. Unmatched factors are ≤e^(-dB). Integrating the nonnegative simplex section and enlarging the radial upper limit gives
 P1 ≤ e²/(n-1)! * I,
 I=∫_0^∞ e^(-dB)(1-e^(-B))^n dB/B.

Let β=Beta(d,n+1). With z=e^(-B), the measure e^(-dB)G^n dB gives total β and normalized z has distribution Beta(d,n+1). For B≥L/2, cost 1/B≤2/L. On 1≤B<L/2, 1/B≤1; by Markov P(z>e^(-L/2))≤d/(N+1)*sqrt(N/d)=O(sqrt(d/N))=o(1/L). On 0<B<1, G≤B and G≤1-e^(-1), so the integrand ≤(1-e^(-1))^(n-1). Finally β≥exp(-O(dL))=exp(-o(n)), by integration over z∈[d/(2N),d/N]: length d/(2N), power at least (d/(2N))^(d-1), and (1-z)^n≥exp(-2d). Therefore I≤Cβ/L. Since (N!/d!)*β/(n-1)!=n/d, this proves E[S]≤C R for R=n/(dL).

## Uniform pair lower bound

Consider Mπ matching i to π(i), with π permuting the first n larger-side agents. Assign each nontrivial cycle of π orientation plus or minus. Within a plus cycle every smaller-side agent prefers his Mπ partner to his M0 partner, and all larger-side agents prefer their M0 partners to their Mπ partners; minus reverses these. Every edge in the union therefore fails to block the other matching. Suppose k smaller agents are in plus cycles and l in minus cycles; m=k+l, h=n-m. Assume 2≤k,l≤floor(R).

For each moved smaller-side agent set b_i=max of its two scores on the union, and for fixed sites use the single score. Define t_j similarly on the larger side. The relevant joint density for b_i on a given order of its two scores is b_i on [0,1]; this already incorporates the orientation probability 1/2. Analogously for t_j; fixed densities are 1. Conditional on all these scores, off-union cells are independent. The event that no off-union cell (i,j), j≤n, has both scores below b_i,t_j ensures it blocks neither matching; this has probability prod_off (1-b_i t_j), bounded below by prod_all (1-b_i t_j). Each unmatched larger-side agent must have all its smaller-side scores U_ij ≥ b_i, producing prod_i(1-b_i)^d. Consequently, the probability P2(π,orientation) of simultaneous stability and the prescribed orientation is at least
  ∫_[0,1]^n prod_i(1-b_i)^d * prod_moved b_i
       * F0(b)^(n-m) F1(b)^m db,
where F_a=∫_0^1 t^a prod_i(1-b_i t)dt.

Write b_i=B z_i, with z simplex, giving radial density B^(n+m-1)/(n+m-1)! times normalized Dirichlet (parameters 2 moved, 1 fixed). Restrict to |B-L|≤log 2 and sum z_i²≤12/n. The latter has mass at least 1/2 uniformly because the expectation is (2n+4m)/[(n+m)(n+m+1)]≤2/n. In that section max b_i≤B sqrt(12/n)<1/2 eventually, so all coordinates legitimately lie in [0,1]. For 0≤w≤1/2, log(1-w)≥-w-w²; hence
  prod_i(1-b_i)^d≥exp(-dB-d sum b_i²)≥c e^(-dB),
since d L²/n→0.
For F_a, writing J_a=∫_0^1 t^a e^(-Bt)dt,
  F_a ≥ J_a - (sum b_i²) J_(a+2) ≥ (1-144/n) J_a for a=0,1.
Indeed J_(a+2)≤(a+2)!/B^(a+3), and J_a≥(1/2)/B^(a+1) for both a eventually. The combined multiplicative loss (1-144/n)^n is bounded below by a positive absolute constant for large n.

We have J0=G/B and J1=G/B² * (1-B e^(-B)/G). Since d/N→0, throughout the window B e^(-B)/G=O(Ld/n)=O(1/R). Thus (1-B e^(-B)/G)^m≥c with m≤2R. Radial factor cancellation leaves 1/B, so
  P2(π,orientation) ≥ c/(n+m-1)! ∫_[L-log2,L+log2] e^(-dB)G^n dB/B
                        ≥ c β/[(n+m-1)! L].
For the final estimate, B is comparable to L, and the Beta(d,n+1) law concentrates (relative variance O(1/d)) in z∈[d/(2N),2d/N], the equivalent radial window.

## Counting pairs

For fixed k,l the number of oriented permutations is
 n!/(h! k! l!) * D_k D_l ≥ n!/(9h!),
where D_r is the derangement count and D_r≥r!/3 for r≥2. Given π, distinct cycle orientations give disjoint score regions. For different π we sum indicator expectations, so the lower bound accumulates legitimately. Dividing each contribution by P1 and using m≤2R=o(sqrt n),
  n!/(n-m)! * (n-1)!/(n+m-1)!
   = prod_{j=0}^{m-1} (n-j)/(n+j) ≥ c.
Thus each ordered pair (k,l) contributes at least c to E[S | M0 stable]. There are ≫R² such size pairs, so E[S | M0 stable]≥c R². Symmetry across all injections gives E[S²]=E[S] E[S|M0 stable], hence
 E[S²]/(E[S])² ≥ c R → ∞.
This is a counterexample to the entire quantification over d_n=o(n), not just an estimate limited to a balanced market.

## Stronger theorem: every positive d=o(n) fails

The same derivation is uniform for every integer d≥1 with d/n→0, making only the following substitutions.

1. With z∼Beta(d,n+1), mean μ=d/(N+1) and E[z²]≤2μ², Paley–Zygmund gives P(z≥μ/2)≥1/8, while Markov gives P(z>16μ)≤1/16. For all large n, the interval z∈[d/(3N),16d/N] consequently has probability at least 1/16. The B window is [L−log 16,L+log 3], still B∼L.
2. Both dL/n and dL²/n tend to zero because log²(t+1)/t→0 at t=n/d→∞. The earlier first-moment upper and product estimates remain unchanged. The first-moment cheap tail uses L sqrt(d/N)→0.
3. Set K=floor(min(R, sqrt(n))) and choose 2≤k,l≤K. The factorial product is bounded below by a constant, as log product is at least −O(m²/n), while the truncated J1 penalty remains bounded since m≤2R.
4. Hence E[S|M0 stable]≥c K² and E[S²]/(E[S])²≥c min(R,n/R). Both R=n/(dL) and n/R=dL grow unbounded, proving divergence for every admissible sequence d.

The argument uses only a stronger independent no-block event between worst scores; no asymptotic integral formula or rural-hospitals assumption is needed.
