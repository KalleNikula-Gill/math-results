# Explicit rational-endpoint and single-mask strengthening

Let A and B be the modulo-900 masks in the main counterexample with 30 canonical representatives apiece: A has CRT digit pattern low/low/high, and B high/high/low. Let w be the same anchored nonnegative common weak complement modulo 900 with nonnegative Fourier transform. Define
    E = {3a,3a+1 : a∈A} ∪ {3b+2 : b∈B} ⊂ [0,2699]∩Z.
This set has exactly 90 elements and maximum 2630. Put V(3n)=w(n mod 900), with V zero on the other two residue classes; V has period 2700, V(0)=1 and is nonnegative. Its nonnegative cyclic Fourier transform is exactly the repeated Fourier transform of w. Each of the three residue classes in 1_E*V uses one of the two original independent mask identities, so 1_E*V=1. Thus E+(0,1) weakly tiles the line, with weak complement Σ_n V(n)δ_n−δ_0. Scaling by 1/3 yields rational endpoints with a positive-definite anchored weak cover.

## No ordinary real-line tiling

Write F(X)=Σ_{e∈E} X^e. It has no cyclotomic divisor Φ_(2^j) for any integer j≥1. Indeed modulo X^(2^(j−1))+1, if C_j(i) counts e≡i mod 2^j, the remainder coefficient at index 0≤i<2^(j−1) is C_j(i)−C_j(i+2^(j−1)). For j=1 through 12, a nonzero coefficient (index, difference) is respectively
    (0,30), (0,30), (0,−7), (0,−1), (0,1), (0,3),
    (0,2), (0,1), (1,1), (0,1), (0,1), (0,1).
For j≥13, Φ_(2^j) has degree at least 4096>2630. The attached short certificate computes all these remainders from the three CRT coordinates.

If E+(0,1) tiles the line, its individual unit intervals, before merging any adjacent ones, also cover exactly once almost everywhere. Their starts are 1-separated and every consecutive gap must equal 1, since any larger gap would leave positive measure uncovered. Thus their starts are a translate of Z, and because 0 belongs to E all translation shifts belong to that same coset. Translate it to Z. Now the integer start indicator b obeys b(n)=1−Σ_{e∈E, e>0} b(n−e). This is a deterministic finite-memory update on a binary alphabet. A repeated state along the forward orbit supplies a cycle, which may be repeated in both directions to give a periodic integer tiling. If its period is T, there are T/90 starts in a period. In particular there is a cyclic tiling by the multiset of E modulo T and a binary mask C modulo T.

For each j with 1≤j≤v₂(T), the tiling equation at the primitive 2^j character forces its zero on C because F does not vanish. Each monic Φ_(2^j) divides the integer mask polynomial for C, hence their product does, with value 2^v₂(T) at X=1. This forces 2^v₂(T) | |C|, contradicting T=90·|C|. Therefore E+(0,1) cannot tile. In particular the finite cyclic mask E mod 2700 has no complement (also seen using j=1,2 alone and |C|=30).

The full weak-tiling conjecture was already disproved by the earlier construction; this proof provides a shorter rational example and a single-mask refinement. This is not a disproof of Fuglede.
