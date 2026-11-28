# The explicit 90-cell example is not spectral

This adds an exact check to the rational weak-tiling disproof; it does not resolve Fuglede.

Let F be the 90-cell mask polynomial of degree 2630 from rational_explicit.md. The exact script rational_spectral_check.py computes all its primitive cyclotomic zero orders:
    3, 10, 30, 36, 45, 54, 90, 100, 180, 270, 300, 675, 900, 1350, 2700.
For each possible n with phi(n)≤2630 (5,104 candidates generated multiplicatively), it evaluates the nonnegative integer energy Σ_{x,y∈E} c_n(x−y), equal to the sum of squared Fourier magnitudes over primitive n-th roots. It also computes gcd(F(X), X^2630 F(1/X)) exactly over Q, of degree 2012. The listed cyclotomic factors already have total degree 2012 and divide both, so any unit-circle zero, which is a common root by reality and reciprocity, is among them. In particular, after anchoring zero, every putative finite spectrum lives in the characters of Z/2700.

## Exact clique bound

Represent that cyclic group as Z/4 × Z/27 × Z/25. For a difference write (a,b,c) for its order exponents on these three coordinates, so its order is 2^a 3^b 5^c. The listed Fourier zero orders forbid every other difference. Suppose a spectrum S has size 90. Split S into six blocks indexed by the parity of the first coordinate and the second coordinate modulo 3. Within one block there are six possible slots (exact first coordinate, second coordinate modulo 9). A slot fixes a single coordinate in Z/25 because any two of its frequencies have a=0, b≤1, and the only possible nonzero difference of this kind has c=0. It has at most three frequencies because only the top 3-digit can then vary.

Any two distinct slots in one block must have c=1 (same low 5-digit, different high 5-digit): if their first coordinates are the same then their second digits differ and (a,b)=(0,2), where only c=1 is allowed. If their first coordinates differ, (a,b)=(1,b) with b≤2, where again only c=1 is allowed. Therefore there are at most five occupied slots per block and at most 15 frequencies per block. Size 90 makes every block saturate. In particular each block has a single low 5-digit, includes both exact first-coordinate values of its parity, and includes all three possible second coordinates modulo 9 of its block.

Any two saturated blocks must have different low 5-digits. If their second coordinates differ modulo 3, then b=3. For opposite parities a=2 and c=2 necessarily; for equal parities choose equal first coordinates so a=0 and again c=2 necessarily. If instead their second coordinates agree modulo 3, the blocks have opposite parities and may choose the same second coordinate modulo 9. Thus a=2,b≤1; the list forces c=2. This requires six different digits modulo 5, impossible. Hence E has no finite exponential spectrum.

## Passage to the intervals

Identify L²(E+(0,1)) with L²(0,1) tensored with C^E. An exponential of frequency λ has vector (exp(2πiλe))_{e∈E} times the scalar exponential on (0,1). If two frequencies are distinct modulo integers, their scalar exponentials have nonzero inner product, so the two vectors must be orthogonal. Thus a complete exponential basis needs exactly 90 active residue classes, and their finite vectors form an orthogonal basis of C^E (otherwise a nonzero orthogonal vector tensored with any scalar function would be missed). This is exactly a finite spectrum for E, just ruled out. Therefore the rational positive-definite weak tile is neither an ordinary tile nor spectral.
