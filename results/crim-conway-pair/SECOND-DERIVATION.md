# Complete proof of CRIM Conjecture 6: the Conway pair (0,1)

We prove a stronger statement. A CRIM partition with an even number of rows plus columns has misère Grundy value 1 exactly when it is empty or is a hook with an even number of rows and an even number of columns. Every position with an odd number of rows plus columns is winning in normal play, so this proves Conjecture 6 for nonempty partitions. The proof is independent of computation.

Here the normal and misère Grundy values are defined by taking the mex of the corresponding values of the one-move options, with empty values 0 and 1 respectively. In particular, for a nonempty position, the misère value is 1 exactly if some option has misère value 0 and no option has misère value 1.

## 1. Boundary words and the two zero values

Represent a nonempty partition by a word starting in H and ending in V, with one H per column and one V per row. Explicitly, start at the smallest row and alternate the increment in row length as H steps with one V step per row. In run blocks the word is
```
H^{a_1} V^{b_1} ··· H^{a_k} V^{b_k},   a_i,b_i ≥ 1.
```
The block (a,b) is **L** if a=1 and b is odd, **R** if b=1 and a is odd, and **A** if it is (1,1), hence both. A left-only block is L but not R; a right-only block is R but not L. Let ℓ count the initial consecutive L blocks, ρ the terminal consecutive R blocks, and f=min(k,ℓ+ρ). Say the word is **full** if f=k and **blocked** otherwise. The empty word is full with f=k=0. Write ε=1 for full and ε=0 for blocked.

Deleting a row deletes a V step, then strips any trailing H steps. This follows from the explicit encoding: deleting a row removes that row's V, and may merge its two adjacent H runs or remove the terminal H run. Conjugation reverses the word and exchanges H and V, so deleting a column deletes an H and strips any leading V steps. The block count can decrease by at most one in any move. A parity-preserving move is precisely removal of an initial L block or a terminal R block: the deleted singleton step strips the remaining odd-length run. These moves reduce f by one and preserve fullness. Indeed, prepending m L blocks to any block sequence U gives
```
f(L-prefix followed by U) = m + f(U).
```
If U is all R both sides equal m+|U|; otherwise the R-suffix stays in U and the L-prefix grows by m. Dually the identity holds for appending m R blocks.

The exact zero classifications are:
- **Normal value 0:** word length even and f even.
- **Misère value 0:** word length even and f+ε even.

Here is a simultaneous proof. Induct on word length. The empty values agree, and every even-to-even move decreases f by one and preserves ε. Thus it is enough to verify that an odd word has an even successor of even f and (possibly different) an even successor of even f+ε. This also proves every odd word has both normal and misère value nonzero.

Decompose an odd word as P C S, with maximal initial L segment P and maximal terminal R segment S. They cannot meet because at least one block has odd length and thus is neither L nor R. Write s=|P|+|S|. The nonempty intervening core C starts with a non-L block and ends with a non-R block.

If s is odd, by symmetry P is nonempty. Delete a V from its last block. If the block is (1,b) with b≥3, this blocks the L-prefix one block sooner, leaving the R-suffix unchanged. If the block is A, this merges its H into the first core block (a,b') to make (a+1,b'), decreasing the L-prefix by one and likewise preserving the R-suffix except in the following case. In both ordinary cases the result is blocked with f=s−1, desired for both rules. The sole exception is when the core is a single block (a even,1), and the merge makes it R. The resulting word is full with f=s odd, hence f+ε even. For the normal rule, instead delete one H of that core block itself, making it R without merging it, so the resulting word is full with f=s+1 even. All these moves delete one step.

If s is even, choose an odd-length core block T. If both exponents of T exceed 1, decrement its odd exponent, which is at least 3. T now has both exponents even and remains neither L nor R; both rules then give f=s even and blocked. Otherwise use conjugation if necessary to take T=(1,b even). If it is not the first core block, delete its H and merge its V-run into the preceding block. This adds even b to that preceding block's V exponent, preserving its L status and making it non-R. The prefix and suffix counts are unchanged, and the word remains blocked with f=s. If T is the first core block, let U be the entire tail after T. Decrementing b turns T into an L block, giving f=|P|+1+f(U). Deleting T's H instead merges its even b into the last block of P, preserving its L-status, or strips those b steps if P is empty. This gives f=|P|+f(U). Each resulting word is even, and for both the fullness flag equals that of U. Thus the two choices have opposite f parity and opposite f+ε parity, as required.

This establishes the odd-word assertions. The even words satisfying the asserted zero criteria have only options ruled nonzero, and those failing a zero criterion have an available appropriate even-to-even move: f is positive except possibly at the empty word or at an even blocked word with f=0, whose values already match the criteria. This completes the induction.

## 2. Candidate classification for misère value 1 on odd words

We prove by strong induction that an **even** word has misère value 1 exactly if it is empty or is an **even hook** in the sense of the question. In boundary terms an even hook consists of two blocks, an L followed by an R; indeed its blocks are (1,r−1),(c−1,1) for positive even r,c. We will simultaneously derive the classification on odd words needed for the induction.

Every odd word has a misère-zero option by Section 1. Thus it has misère value 1 iff it has no option of misère value 1. Assume all smaller even words have the claimed value-1 classification. The even successors that must be avoided are then only even hooks and empty; the odd successors are exactly the two eligible endpoint deletions, when legal.

Fix the core C of the odd word, let d be its block count, and denote by G(i,j) the Boolean indicator of misère value 1, where i,j are the counts of retained L-prefix and R-suffix blocks. Peeling removes the farthest block on the selected side and does not change C. Read this as a grid on the prefixes and suffixes of the original word that can survive these moves. Let H(i,j) indicate a move to an even hook or to empty. Then
```
G(i,j) = NOT [ H(i,j) OR G(i−1,j) OR G(i,j−1) ],
```
with an absent predecessor omitted. All appeals to the classification of even words here are to strictly smaller positions.

**Core of at least two blocks.** Then G(i,j)=1 iff i+j is even. For d≥4, there are no H flags because one move reduces block count by at most one. If d=3, an H flag could occur only at i=j=0. But merging either neighboring pair or removing an endpoint leaves the opposite endpoint unchanged, which is not eligible in the orientation required by a hook. If d=2, there is no H flag at (0,0), since keeping two blocks allows changing just one block, whereas the first is not L and the last is not R. H flags can then occur only at i+j=1, where G is already 0 due to the move to (0,0). The recurrence in all these cases gives the asserted parity.

**One thick odd core block (a,b≥2).** Again G(i,j)=1 iff i+j is even. This core alone cannot move to empty or a two-block hook. A potential H flag on i+j=1 does not affect the zero values there. At i+j=2 a move to a two-block hook must remove or merge a block; it cannot remove the thick block and cannot make that block thin in a merge. In fact a merge involving it only adds to one of its exponents. Thus no such H flag occurs. At larger i+j the block count excludes H.

**One thin odd core block.** By conjugation it suffices to take T=(1,b) with b positive even. Set e=0 if b=2 and e=1 otherwise. Set q=1 if the first block of the R-suffix is right-only, q=0 otherwise (the choice for an empty suffix is immaterial). This first block is the one nearest T and survives each suffix peel unless the suffix disappears. The six small grid entries are
```
(i,j)       (0,0) (0,1) (1,0) (0,2) (1,1) (2,0)
G(i,j)         0     0     e     q     0    1−e.
```
To justify them, at (0,0) the position can move to empty. At (0,1) decrement b to make T an L block, yielding an even hook. At (1,0) a hook requires T to become R by decrementing b, possible exactly at b=2. At (0,2) deleting T's initial H removes T and leaves a hook exactly when the first R block is A. If instead that first R block is right-only, no other deletion yields a hook: changing the first block via a merge could only delete that next block's H, whose run is not singleton; a merge that leaves T unchanged leaves the first block not L. At (1,1) delete the unique H of T, merging its even V-run into the preceding L block, and leaving an even hook. At (2,0), T cannot be trimmed from the right (its V-run has length at least two), and any merge involving T either increases or leaves its V exponent, so no move to two blocks ends with R. These H tests, together with the recurrence, give the displayed entries. For i+j≥3 an H flag is impossible by block count. Put s=i+j. The resulting classification for these larger sums is the following table; each entry states exactly when G=1:
```
(e,q)    conditions
(0,0)    (i>j and s even) or (i<j and s odd)
(0,1)    s even
(1,0)    s odd
(1,1)    (j≤i and s odd) or (j≥i+2 and s even).
```
For a direct check, take the NOR of the two preceding entries. When e≠q the diagonal s=3 is constant, after which it alternates. For (0,0), the rule alternates on each side of i=j; on the diagonal the two predecessor flags are 0 and 1, so G=0, and at i=j±1 the parity of s gives the displayed values. For (1,1), the corresponding zero diagonal is j=i+1; its two predecessor flags are 0 and 1, and at j=i or j=i+2 one gets the displayed parity. Along either axis there is just one predecessor and the entries alternate above s=3. These checks along with the six base entries verify the table by induction.

## 3. Completing the strong induction on even words

For the induction step on an even nonempty word, Section 2 is available for all odd successors. An even hook has a misère-zero successor by Section 1. Its even successors each consist of just one block, so none has misère value 1 by induction. For its odd options, decrementing the long exponent of the first or last block makes a thin core with one trailing R (after conjugation if necessary), and that has G(0,1)=0. Deleting a singleton step at the inter-block junction, possible when its block is A, instead merges the hook into a single thin odd block, with G(0,0)=0. These are all remaining moves. Thus the even hook has misère value 1.

Any other even word with misère value 0 is already excluded. We show that all remaining even nonhooks have an odd successor with G=1, so cannot themselves have misère value 1.

**Blocked case.** By Section 1, s=ℓ+ρ is odd. After conjugating if necessary, delete a V in the last L of the nonempty L-prefix. If its V-run has length at least three, the deletion creates one more core block. Otherwise the block is A; deleting its V merges its H into the first core block and leaves the core block count unchanged. In both cases the new prefix-plus-suffix count is s−1. The only possible exceptional expansion of the R-suffix would require the old core to be a singleton (a even,1), which has odd length and is impossible for this even word. If the resulting core is a singleton at all, the old core was a singleton of even length, neither L nor R, hence both its exponents were at least 2; the merge leaves both at least 2. So the odd successor has either at least two core blocks or a single thick core block, in both cases with even prefix-plus-suffix count. Section 2 gives G=1.

**Full case.** By Section 1 the block count k is even. Fullness means all left-only blocks precede all right-only blocks, in a sequence otherwise composed of A blocks. Let L be the index of the last left-only block, or 0 if absent; let R be the index of the first right-only block, or k+1 if absent.

- **k=2, not a hook.** Up to conjugation the two blocks are an L and then a left-only block. If the first is A, delete its V, merging to a single thick odd block (2,b odd≥3), with G=1. Otherwise decrement its V-run, leaving two core blocks with ℓ+ρ=0, also with G=1.
- **General positions far from the ends.** If L≥4, delete the unique H of block L−2, which merges its V with the preceding block. The merged block (1,positive even) becomes the first central block; the last left-only block is now the third central block, after which all remaining blocks are R. Thus the odd result has exactly three core blocks and (k−1)−3=k−4 endpoint blocks, an even number. Its G is 1. Conjugation similarly handles R≤k−3. Henceforth L≤3 and R≥k−2.
- **k≥10.** Blocks 4 through k−3 are all A. Delete the H of block p=k/2+2, merging it with the preceding A (both are in that interval). The core is (1,2), with i=p−2 and j=k−p. Here i>j and i+j=k−2 is even, so G=1 for either q.
- **k=8.** Blocks 4 and 5 are A. If block 6 is right-only, delete H of block 5. The resulting core is (1,2), with i=j=3 and q=1, yielding G=1. Otherwise block 6 is A, and deletion of its H merges two A blocks and gives the same core with i=4>j=2 and G=1.
- **k=6.** The first three blocks are L and the last three R. Delete a V of block 2. If block 2 is left-only and block 3 is also left-only, the odd core has two blocks and four endpoint blocks. If block 2 is left-only and block 3 is A, the thin left core has i=1,j=4,q=0; either e gives G=1. If block 2 is A, the merge gives a thick singleton (2,b≥3) with four endpoint blocks when block 3 is left-only. When block 3 is A, it gives the mirror of core (1,2) with i=3,j=1, again with G=1.
- **k=4.** If L=3, delete V of block 2. If block 2 is left-only, the core has two blocks and two endpoint blocks. If block 2 is A, it merges to a thick singleton (2,b≥3) with two endpoint blocks. In either case G=1. Conjugate this case to handle R=2. Otherwise the first two blocks are L and the last two R. Delete V of block 1. In the four cases for the first two blocks, respectively (left-only,left-only), (left-only,A), (A,left-only), and (A,A), the resulting core is: two blocks with s=2; a thin left core with i=0,j=3,q=0; a thick singleton with s=2; and a mirrored thin core (1,2) with i=2,j=0. Each has G=1.

This covers all even words. The strong induction proves the claimed value-1 classification. The normal zero classification makes every even hook a normal losing position (k=f=2), and excludes all odd words from the Conway pair (0,1). Consequently the nonempty positions with that pair are exactly the even-by-even hooks, as conjectured.
