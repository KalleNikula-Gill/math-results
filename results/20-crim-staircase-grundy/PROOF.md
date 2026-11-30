# Complete solution of CRIM Conjecture 4

The normal Sprague–Grundy value of the staircase S_n=[n,n−1,…,1] is 0 for even n, 1 for n=1,3,5, and 2 for every odd n≥7. This is the revised 2026 staircase conjecture. The proof uses finite, exact symbolic verifications of boundary-block **types**, followed by strong induction; the abstract verifications cover arbitrary exponent magnitudes and are not a scan bounded in perimeter or staircase size.

This file and [even-word exclusion](even_one_exclusion.md) provide the reduction and proof; [guarded cells](guarded_cells.md) gives the simple hard-barrier lemma used in that companion proof. The move model and normal g=0 theorem can also be read in the proof of CRIM Conjecture 1.

## 1. Exact rules used

Write a nonempty boundary word as H^{a₁}V^{b₁}···H^{a_k}V^{b_k}, with positive exponents, k blocks and perimeter equal to the sum of all exponents. A block is L if a=1 and b is odd, R if b=1 and a is odd, A=(1,1) if both, and **thick** if both exponents exceed 1; otherwise it is **thin**. A left-only / right-only block is abbreviated L_+ / R_+. Write ℓ for the maximal initial L run, ρ for the maximal terminal R run, and f=min(k,ℓ+ρ). Full means f=k.

A legal move deletes one H or V. If it reduces a positive exponent without killing a run, decrement that exponent by one. If it deletes a singleton first H or last V, strip its now-dangling adjacent run. Otherwise deleting a singleton run merges the immediately adjacent runs (with exponent the sum of their lengths). Stripping deletes one block; merging also reduces block count by one; other moves keep block count. Conjugation reverses the word and swaps H with V. The only parity-preserving moves are precisely removal of a first L or final R block; they decrease f by one. In particular, odd words that have at least one block of odd length have disjoint eligible endpoint runs, because that block is neither L nor R.

We use the established exact normal-zero rule:
```
g(w)=0  iff  perimeter(w) is even and f(w) is even.
```
An N-position means g(w)>0. Every N-position has a g=0 child by mex. On each N-position, g=1 iff no child has g=1, and if it is not g=1 it has a g=1 child and is g=2 iff no child has g=2.

The companion theorem in [even-word exclusion](even_one_exclusion.md), with exact executable `even_one_exclusion.cpp`, proves:
```
For every even-perimeter word with k≥6, g≠1.
```
Consequently, for an odd word with k≥7, the g=1 test is exactly NOR on its two possible parity-preserving end peels; its parity-changing children are even of k≥6, none with g=1.

## 2. A uniform even-N exit from odd words

Every odd word with f>0 has an even successor with odd f. If f=0 and there is no such successor, it has g=1 (there are no parity-preserving moves and all successors have g=0).

For completeness let the odd word have disjoint maximal eligible ends P and S bracketing nonempty core C, so (s=|P|+|S|=f). If s>0 is even, take a nonempty eligible end, say P by transpose. Delete V in its last L block. If that block is not A this breaks its eligibility; for A it merges its H into the first non-L core block, giving H-length at least 2, still not L. Normally the R count is unchanged and f drops to s−1 odd. The sole exception is singleton core (a even,1), where adding one H makes the core R and f=s even. Instead decrement the core's H-length to odd, making it R without merging. Then f is the original number of blocks s+1 odd.

If s is odd, choose an odd-length block T in the core. When T is thick, decrement its odd exponent to make both even, retaining noneligibility at both ends and f=s. Otherwise reflect to T=(1,b even). If it is not first in C, delete its singleton H, adding its even V-length to the preceding block. This preserves the preceding block's L eligibility and makes it non-R. Neither endpoint run changes, even when T was last in C. If T is first in C, one may instead either decrement its even b, making it L, or delete its H, merging into the preceding L or stripping if there is none. The resulting f values differ by one: they are |P|+1+f(U) and |P|+f(U), where U is the suffix after T. Prepending m L blocks adds m to f, including when the suffix is entirely R. Both results are even and one has odd f. Every move used here reduces the block count by at most one.

## 3. The small exact g=2 seam

The two following tables are finite symbolic verification results, with replay code included. The clipping preserves the parity and all tests against 1.

**Small seam (k≤5).** The value min(g,3) depends only on the exponent types 1,2,3,4,5, where 1,2,3 are exact, 4 stands for even ≥4 and 5 for odd ≥5. These are the *coarse types*. For verification refine to 1,2,3,4,5,6,7, where 1–5 are exact, 6 even ≥6, and 7 odd ≥7. Every legal move from a refined type vector gives an exactly determined coarse successor type, including the merge of two positive exponents. Define the candidate table by recursion on the smallest representatives, clipping each successor; the canonical perimeter strictly decreases. Then verify on every refined vector that mex truncated to 0,1,2,≥3 gives its coarse prediction. Even P inputs need no search by the zero rule. This is the exhaustive finite check in `low_five_abstraction.cpp`, with non-P counts 31, 1344, 67168, 3283944 and 160950976. Since the legal move type map is exact for every refined type, the verified recurrences constitute a strong-induction proof of the table for all magnitudes. The checker also verifies S_1,S_3,S_5 have g=1.

**Odd k=6 seam.** Exactly the odd six-block words of form
```
       L , L_+ , A , A , R_+ , (a even,1)
```
or their transposes have g=2. This formula permits all positive exponents meeting its equality and parity conditions.

The proof of this seam is a mutual induction for k=6. For an even six-block N-position, g≠1 by the companion theorem. Its even successors (end peels) are P. Its odd successors are either exact k≤5 entries, or odd k=6 entries of the candidate template. Thus an even f-odd six-block word has g=2 exactly when none of those odd successor flags is true. This test depends only on the coarse input: exponent-decrement ambiguity 4→3 or odd≥5 makes no difference to the odd-six template (which in those positions only discriminates parity, 1, and odd≥3), and every block-losing option's coarse result is uniquely determined. Therefore its even-six g=2 indicator is exactly determined by the coarse vector, assuming the odd-six induction hypothesis at smaller perimeter.

For an odd six-block word, g=1 exactly when it has no child of g=1; the only relevant children are block-losing k≤5 because same-k options are even and the global exclusion applies. This also is exact on coarse types. For an odd non-g1 six-block word, verify its g=2 status by checking its children for g=2: block losses use the small table, and same-k even children use the preceding even-six candidate. When decrementing an exponent in coarse class 4, its value may really be exactly 4 or a larger even value, so test both child types 3 and 5. Every other decrement's resulting coarse type is unique. For template membership to be true, no possible option may be g=2. For a nonmember of normal g≠1, it suffices that at least one move **always** gives g=2, regardless of that move's refinement. The exact check in `odd_two_exclusion.cpp` verifies this on all 122070312 odd coarse six-block vectors, of which 48 coarse vectors are template members. Thus the same mutual strong induction makes both the template and the even-six g=2 lookup exact for all exponent sizes.

We will use that an even seven-block word with a thick block cannot have an odd six-block g=2 child. Indeed the template has all blocks thin. An inverse block-losing move on a thin word either inserts a thin endpoint block, or splits a run into two positive runs separated by a singleton of the opposite letter. If it split H lengths, the original V-length was one (a nontrivial H run in a thin block forces this), so the two resulting blocks remain thin; the same argument applies when splitting V. Thus all seven-block predecessors of the odd-six template are thin.

## 4. Exclusion of odd g=2 from seven blocks upward

Induct strongly on perimeter, with both statements understood together:
- every odd word of k≥7 has g≠2;
- every even word of k≥8 with odd f has g=2.

For the even part, the companion theorem gives g≠1 and the zero theorem gives g≠0. Its even successors are P, and its odd successors have at least k−1≥7 blocks and thus g≠2 by induction. This proves g=2. Similarly, when considering a smaller even seven-block N-position in the odd step, it is g=2 iff it has no odd six-block template child: these are its only possible g=2 children (all odd seven-block children are smaller than the current odd input). In particular all such even seven-block N-positions containing a thick block are g=2.

For odd words f=0 is harmless: with k≥7 there are no odd moves and no even g=1 options, so g=1. If k≥9 and f>0, use the even-N exit of Section 2, which leaves k≥8 and hence g=2 by induction. The odd original cannot also have g=2.

It remains to prove the odd steps k=7,8 for f>0. The following cases need no finite verification:

- **k=8, at least one thick block:** use any even-N exit. A same-k exit is g=2 by induction. A block-losing move retains a thick block if there was one: stripping removes only a thin block, and a singleton merge affecting a thick block preserves or increases both of its exponents. Thus a k=7 exit is thick, hence also g=2.
- **k=7, odd f, at least two thick blocks or one thick block with an exponent ≥3:** If an exponent in a thick block is at least 3, decrement it. Otherwise all thick blocks are (2,2); decrement one while retaining another thick block. The modified block remains neither L nor R: in the (2,2) case its decrement goes to (1,2) or (2,1), still ineligible. Then f stays odd and the even exit is a thick seven-block N, of value 2.
- **k=7, even positive f and a thick block:** if some left-only block is at an index p≡ℓ (mod 2) in the initial L run, decrement its long V exponent. The R-suffix is unchanged, f becomes p−1+ρ odd, and the thick block survives. So this is a same-k even N of value 2. There is the analogous move when a long R occurs at distance p≡ρ from the right end.

The remaining source types are precisely covered by the following finite enumeration in `odd_two_exclusion.cpp`:
1. thin odd words of k=7 or 8 (9 coarse possibilities per block);
2. odd k=7 with odd f, exactly one thick block (2,2), and all other blocks thin;
3. odd k=7 with even positive f, a thick block, and every L block in the parity class p≡ℓ (or R block at distance p≡ρ) equal to A. Transpose to ℓ≥ρ. Their designated maximal endpoint counts are enumerated, so the arbitrary core has at most five blocks (because f≥2).

For each source type, g=1 is tested exactly by the odd endpoint-peel NOR down to six blocks. At six blocks the only possible g=1 options are the k≤5 exact block-loss options; larger even g=1 flags are ruled out. If the odd source is not g=1, the checker finds a single move guaranteed to give g=2 on each refinement of that move, using the k≤6 exact table, the conditional k=7 even test against the six-block template, and the conditional even k=8 test f odd. Odd successors of k≥7 are never used as g=2 witnesses. From any coarse type, each decrement is exact except the class 4 alternatives 3 and 5, and merged/stripped outcomes have unique coarse type. Therefore the verified move works on every actual exponent vector of the claimed type. All 18238236 enumerated odd k=7 representatives and 21523360 thin odd k=8 representatives pass. This closes both steps of the strong induction.

## 5. The staircase formula

The staircase has word A^n. For even n it is P by even perimeter and f=n. The k≤5 table handles 1,3,5. For odd n≥7, there are two kinds of options:

- The boundary peels both give A^{n−1}, of value 0.
- Every other move gives A^i(1,2)A^j or the transpose, with i+j=n−2. The companion theorem and its verified small seed give g=1 exactly when i>j on this odd diagonal. In particular a g=1 child exists.

For n=7 the odd options have six blocks and cannot have g=2 by the exact six-block template (none has both L_+ and R_+). For all odd n≥9 the odd options have at least eight blocks and cannot have g=2 by Section 4. Their parent has g=2 by mex. This proves the conjecture.

## Reproduction

Use any conforming C++20 compiler with ordinary optimization, e.g.:
```sh
g++ -O3 -std=c++20 even_one_exclusion.cpp -o even_one_exclusion
./even_one_exclusion
g++ -O3 -std=c++20 low_five_abstraction.cpp -o low_five_abstraction
./low_five_abstraction
g++ -O3 -std=c++20 odd_two_exclusion.cpp -o odd_two_exclusion
./odd_two_exclusion
```
They need no network, datasets, arbitrary-precision packages or randomness. The first and third say ALL VERIFIED / ALL ODD VERIFIED and check their small intermediate seams. The second prints the five refinement counts and checks small odd staircases. Each table is defined by canonical word moves and finite type rules; analytical induction is what extends the results to every perimeter and staircase size.
