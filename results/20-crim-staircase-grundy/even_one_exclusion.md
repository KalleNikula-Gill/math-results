# Global even-perimeter value-1 exclusion above five boundary blocks

This is a complete computer-assisted universal theorem, not a bounded-perimeter scan:

> If an even-perimeter CRIM diagram has at least six boundary blocks, its normal Grundy value is not 1.

It proves a uniform g=1 reply on every odd staircase S_n with n≥7 and hence its value is **at least** 2. It alone does **not** exclude value 2 among odd responses, and does not prove Conjecture 4.

## Encoding and small symbolic base

Use f, L, R, and A=(1,1) as in the main proof. Exact normal zero is even perimeter and even f. Any non-P position has a g=0 option, so its g=1 indicator is the NOR of the g=1 indicators of its options. If odd, the only odd options are eligible end peels, and its maximal L-prefix and R-suffix are disjoint.

For k≤5, label even words by replacing each exponent with its type in {1,2,3,4}, where 3 means odd ≥3 and 4 means even ≥4. Label odd words with {1,2,3,4,5}, with 4 meaning even ≥4 and 5 odd ≥5. The even label convention is also used for k=6, at which the prediction is that the g=1 flag is constantly false on even words. For the other values the candidate flag is computed by recursively playing on the smallest representatives and clipping each resulting word to its own parity's convention; the clip does not increase perimeter and a move strictly reduces perimeter, so this computation is well-defined.

Here is the universal finite test. For an odd word, every move's child type is already determined by its type vector. A parity-changing move goes to a coarser even type so, e.g., 4 or any larger even decrement gives odd ≥3. An odd-to-odd move is a full end peel, and changes no surviving exponent. Merges add the neighboring positive exponents; the parity and minimum thresholds determine the resulting even type. For an even word, refine to six types {1,2,3,4,5,6}, where 1–4 are exact, 5 means odd ≥5 and 6 means even ≥6. Then every possible child type is determined, including decrement of 4 versus 6, and every merge that adds a high exponent. Checking the NOR prediction on every refined even-N vector gives an induction certificate for arbitrary exponents. Even P cases are already known. The loop may suppose a leading L block because even f odd forces some eligible endpoint, and transpose exchanges the sides without changing flags or clipping.

The supplied checker `even_one_exclusion.cpp` verifies the small base for k=1,..,6 and two useful further conditions from its actual k=5 table:
1. A blocked even word of five blocks never has g=1.
2. An all-L word of five blocks ending in a left-only block never has g=1 (and reflect).

The numbers of refined even-N inputs up to the chosen transpose convention are 3, 39, 1710, 59859, 2162376, and 77816133. In particular the k=6 constantly-false prediction is exact.

## Odd peel grid in the large induction

Assume inductively the theorem for all smaller even perimeters. For any smaller odd word write it as P C S with maximal L-prefix P and R-suffix S and core of d blocks. To compute its g=1 flag, retain i blocks of P nearest the core and j of S nearest the core. At every grid cell with d+i+j≥7, any even successor has k≥6 and hence g≠1 by induction. The exact flag is therefore the NOR of the two predecessor flags at (i−1,j) and (i,j−1), omitting nonexistent entries. Cells with d+i+j≤6 use the symbolic seam. In particular:
- d≥7 gives flag 1 exactly for even i+j.
- d=6 has the same checkerboard if the core flag is 1.
- d=5 has the same checkerboard if the core flag is 1, since the two cells at i+j=1 are already forced 0 by that core regardless of their even options.

A core of d≥5 with **one hard end, the opposite ineligible** has g=1. Its odd core has no same-parity peel. Its even non-P options can only enable the opposite end and leave the hard end untouched. Such options have k≥4 and are excluded from g=1 by the hard barrier lemma of guarded_cells.md. Thus the odd core has g=1 by exact mex.

## Even sources with a blocked core

Let an even non-P source have core size d and endpoint counts ℓ,ρ with odd s=ℓ+ρ. Up to transpose suppose ℓ>0. Breaking its last L block by deleting V decreases f to s−1 (even), and makes the core remain of size d if that L is A (from the H merger), or size d+1 if it is left-only (from decrement of its long V-run), apart from a singleton-core compensation irrelevant when d≥5.

- If d≥5 and last L is A, the new first core block is hard against L: its old successor was non-L, so its new H exponent is either ≥3 or is 2 with even V exponent. The new odd core begins hard and ends non-R, giving flag 1, and its retained even f gives the desired odd g=1 witness.
- If d≥6 and last L is left-only, the core now has ≥7 blocks, so even f suffices.
- If d=5 and last L is left-only, the new core has six blocks, beginning (1,even b) followed by the old first core block (non-L). An even k=5 option from a block-reducing move at its left cannot make an L end grow: deleting H of this first thin block exposes the original non-L block, and a singleton H-deletion in the next block can only add an even V exponent. An activation at the other end retains the first block, which is neither L nor R, so its target is blocked. Therefore any k=5 even N option has g≠1 by the small blocked seam, while every even k=6 option is automatically not 1. Thus the odd core has g=1, giving the same even-f witness.

It remains d≤4. Write ℓ=max(ℓ,ρ) after transposing if needed. If d is even and d+ℓ≥7, delete V in left block p=d+ℓ−6. This is a positive index strictly before the end of the L-prefix. The new f=p−1+ρ=s+d−7 is even. If that block is left-only, its V decrement adds a blocker and yields a 7-block core, already good. If it is A, the new core has six blocks and begins (2,odd b); it still ends non-R. A block-losing left move cannot make an L-prefix (any H deletion leaves H≥1 but preserves block count; deleting a singleton V merges more H into it; adding e.g. next V does not change its H). A block-losing right activation keeps this first block, neither L nor R, so its even k=5 target is blocked. The core flag is therefore 1 by the blocked k=5 seam, and even f suffices. If d is odd and d+ℓ≥8, instead use p=d+ℓ−7, giving even f=s+d−8 and a core of ≥7 blocks.

The only residual blocked cases are hence d=1,2,3,4 with ℓ≥ρ, odd ℓ+ρ, and ℓ≤7−d for odd d, ≤6−d for even d. They are a finite set of **type vectors**, not actual exponent bounds. Each L/R endpoint has three possibilities (short A, long exponent 3, odd exponent ≥5), and each core exponent has the six exact-move types. The checker enumerates all such type vectors with even perimeter and k≥7, insists on the designated endpoints being maximal, and finds an odd g=1 option using the peel grid.

## Full even sources

A full even N word has odd k. All blocks are L or R and no right-only block precedes a left-only block. Let m_L be the last index of a left-only block, m_R the analogous distance from the right to its first right-only block (zero if absent).

If m_L≥7, delete H in block p=m_L−5. It merges two L blocks, yielding an odd core of size six with first block (1,even b), all other core blocks L, and its last left-only. The new f=k−7 is even. At the six-block core any even k=5 non-P option from a left strip or merge is all-L and ends left-only. Right block-losing moves cannot produce an R tail: the final left-only block has singleton H and V-length at least 3, so deletion of its H or merging from the preceding block leaves a non-R tail. Other block-losing moves leave both ends ineligible. Thus no even k=5 option has g=1 by the all-L seam; no even k=6 option has g=1 by the base. This gives core flag 1 and hence even-f flag 1. Reflect for m_R≥7.

Otherwise only the first six positions can contain left-only blocks and only the last six can contain right-only blocks. For odd k≥25, positions 7 through k−6 are A. Delete H at p=(k+3)/2, merging two central A blocks. The new single odd core is (1,2), with i=p−2>j=k−p, and the nearest five blocks on each side are A. Consequently the diagonal i'+j'=5 of its peel grid is exactly the near-staircase seam (0,0,0,1,1,1), in increasing i'. The checker also verifies this seam by its small table. Above this diagonal there are no even g=1 options; the NOR recursion gives flag 1 for odd i+j with i>j, even i+j with i<j, and 0 on i=j (verify by the induction on the next diagonal). Thus there is a g=1 witness.

The only residual full cases have k=7,9,..,23, m_L,m_R≤6. The checker enumerates the three eligible leading/trailing types, allowing overlap if k<12 but correctly disallowing an R-only before an L-only, and finds an odd g=1 witness by the same peel-grid rule.

This proves the theorem by strong induction on perimeter. The checker is a finite certificate for only the residual type contexts derived above; one legal move's type is determined in each context, so it applies to all exponent magnitudes. Compile with `g++ -O3 -std=c++20 even_one_exclusion.cpp -o even_one_exclusion` and run the executable; it verifies the small seam and all residual cases, printing `ALL VERIFIED`.

For odd S_n, n≥7, the near responses (1,2) with A padding have the verified seam at i+j=5; above it the theorem makes all H flags zero and the same NOR gives g=1 iff i>j at odd i+j. The other even response g=0 is known. Hence g(S_n)≥2 for every such n. The exact equality requires the additional odd g=2 obstruction.
