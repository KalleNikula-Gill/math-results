# Positive-definite weak tiling: two counterexamples from one cyclic mask

This proof answers two distinct questions from Kiss, Londner, Matolcsi and Somlai. Both are listed separately in the index.

## Result

A 90-point set E in Z/2700 has a normalized nonnegative positive-definite weak complement, but cannot tile properly. This fully disproves Problems 1.1 and 1.2 of Kiss, Londner, Matolcsi, and Somlai. Not a counterexample to Fuglede.

## 1. Two CRT masks

Use r(i,j,k) = (225i + 100j + 576k) mod 900, always between 0 and 899. Put A=r({0,1}×{0,1,2}×{0,5,10,15,20}) and B=r({0,2}×{0,3,6}×{0,1,2,3,4}). Both have 30 points. Let E = {3a,3a+1 : a∈A} ∪ {3b+2 : b∈B}. The phases are disjoint modulo 3.

## 2. Anchored weak cover

Define W(n) by gcd(n,900): its nonzero (gcd, weight) pairs are (1,10),(2,10),(3,8),(4,10),(9,8),(15,12),(30,45),(60,45),(75,12),(90,60),(900,240). The two masks both satisfy ∑W(n−a)=240 at all 900 shifts. Put V(3n)=W(n)/240 in Z/2700; V=0 off multiples of 3. For each of the three residue classes, the E convolution uses exactly one of the two mask equations. Thus 1_E*V=1 and V(0)=1.

## 3. Fourier positivity, exact

The unnormalized Fourier coefficients of W are constant across characters with the same order. The nonzero pairs (order, coefficient) are (1,7200),(10,1200),(15,1800),(18,240),(30,1200),(90,240),(100,300),(225,270),(300,300),(450,270),(900,300). All others are zero. Each was verified by summing the 11 weights times the Ramanujan sums for their gcd classes. Fourier coefficients of V are repeated coefficients of W divided by 240, hence nonnegative.

## 4. No proper complement

In Z/2700 the order-2 and order-4 Fourier coefficients of 1_E are both 30: the residue count differences are C₂(0)−C₂(1)=30, C₄(0)−C₄(2)=30, and C₄(1)−C₄(3)=0. A proper complement must vanish at both orders. Its four residue counts modulo 4 would therefore all be equal. Its size must be 2700/90=30, which is not divisible by 4. This is the whole finite non-tiling obstruction.

## 5. Failure of (T1)

The mask polynomial F(X)=∑_{e∈E}X^e has no factor Φ_(2^j) at any order. Reduce mod X^(2^(j−1))+1; for j=1,…,12 an exact nonzero remainder coefficient (index, value) is (0,30),(0,30),(0,−7),(0,−1),(0,1),(0,3),(0,2),(0,1),(1,1),(0,1),(0,1),(0,1). For j≥13 the factor degree is >deg F=2630. The product in (T1) is odd, yet F(1)=90.

## 6. Rational real-line variant

E+(0,1) weakly tiles by V after subtracting the atom at zero. In a proper tiling all unit pieces abut, so their starts, and hence all shifts, lie on one translate of Z. Normalize to Z. The tiling recurrence determines the next binary start from the preceding deg F bits; a repeated state gives a periodic tiling of period T. All primitive 2-power orders dividing T would be zeros of the start mask since F has none. Evaluating their cyclotomic factors at 1 forces 2^v₂(T) to divide T/90, impossible. Dividing endpoints by 3 gives the rational example.

## Primary source

[Problems 1.1 and 1.2 in the original paper](https://arxiv.org/html/2411.03854v3#S1.SS2).

## Reproduce the exact arithmetic

Run `python3 rational_certificate.py` to replay the anchored convolution equations, Fourier positivity and prime-power remainders. The proof and code use exact integer arithmetic.

## Scope

This is not a counterexample to Fuglede’s conjecture or to the ordinary Coven–Meyerowitz conjecture. The optional separate notes cover the rational interval lift and nonspectrality.

The interval construction arising from the same masks is discussed in [Weak tiling by intervals](../weak-tiling-intervals/PROOF.md).
