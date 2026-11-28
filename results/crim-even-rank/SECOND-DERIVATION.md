# Complete solution of the CRIM even-rank conjecture
## Stronger conclusion: exact characterization of all losing positions

Let λ be a nonempty integer partition with r positive parts and largest part c. Trace its monotone Ferrers boundary as a word starting with H and ending with V, using H for a horizontal step and V for a vertical step. Explicitly, from the smallest row to the largest, write λ_r copies of H followed by V, then λ_{r−1}−λ_r copies of H followed by V, and so on. Let the nonzero run lengths be

    w = H^{a₁} V^{b₁} H^{a₂} V^{b₂} ··· H^{a_k} V^{b_k}.

Call (a_i,b_i) a *block*. A block is L if a_i=1 and b_i is odd; it is R if b_i=1 and a_i is odd. The block (1,1) is both L and R. Let ℓ be the length of the all-L initial segment of the block sequence, ρ the length of its all-R terminal segment, and define

    f(w) = min(k, ℓ+ρ).

The empty word has length zero and f=0. We prove:

> A CRIM position is losing if and only if its word has even length and f(w) is even.

Since the length is r+c, congruent to |r−c| modulo 2, this proves the entire even-rank conjecture.

### 1. Moves and the even part of the game

Deleting a row deletes its V step from the word. If it deletes the only top row of its length, there may be dangling H steps at the end, which are then stripped; otherwise there is no strip. This follows directly from the explicit word construction: removing the row removes its V, and the two consecutive H runs concatenate if present. The conjugation of a Ferrers diagram reverses the word and swaps H and V. Thus deleting a column deletes the corresponding H step and then strips any dangling initial V steps. Empty results are allowed.

A move that preserves word-length parity must strip an odd number of steps in addition to its chosen step. Consequently, the parity-preserving moves are precisely:
- delete the first whole block when it is L, using deletion of its unique H;
- delete the last whole block when it is R, using deletion of its unique V.

Every such step decreases f by one. To see this, for any block sequence U and any prefix P consisting of m L-blocks, one has

    f(PU) = m + f(U).                                      (1)

If U is entirely R, both sides equal m+|U|. Otherwise the terminal count ρ is entirely in U, while the initial count increases by m, proving (1) from the definition. Similarly, appending m R-blocks increases f by m. In particular, f>0 guarantees an available parity-preserving move.

### 2. The odd-word lemma

We show every odd-length word has a move to an even-length word with even f. For an odd-length word write the block sequence as A C B, where A is its maximal L-prefix and B its maximal R-suffix. At least one block has odd length and hence is neither L nor R. Thus A and B cannot meet, C is nonempty, and f=|A|+|B|=:s. The first block of C is not L and its last is not R. Reversing the word and exchanging H and V transposes blocks and exchanges the roles of L and R.

**Case I: s is odd.** At least one of A,B is nonempty. By symmetry suppose A is nonempty, and let its last block be (1,b).

If b≥3, delete a V there. The block becomes (1,b−1), no longer L, and C and B are unchanged. The initial L count decreases by one, the terminal R count is unchanged, and f becomes s−1, which is even.

Otherwise b=1. Delete this block's V, which merges its H with the H run of the first block T=(a,b') of C, forming (a+1,b'). The new block is not L. The L-prefix therefore shrinks by one, and the R-suffix is unchanged unless C consists solely of T and the new merged block is R. In the unchanged case f is s−1. In the exceptional case, b'=1 and a is even. Instead of deleting that V from A, delete one H from T itself. The resulting T=(a−1,1) is R, so every remaining block belongs to the L-prefix A or to an R-suffix consisting of the modified T and B. Hence f equals the total block count k=s+1, which is even. All moves in this case delete exactly one step of the word.

**Case II: s is even.** Choose an odd-length block T=(a,b), necessarily in C.

If a,b≥2, the odd exponent is at least 3. Decrement it by deleting one step of that type. Both resulting exponents are even and positive, so T stays neither L nor R. The endpoint counts do not change, giving f=s.

Otherwise, by symmetry assume T=(1,b) with b positive even. If T is not first in C, delete its unique H. Its V-run merges into the V-run of its preceding block. Adding the even number b to that preceding exponent preserves the preceding block's L-status and gives it at least three V steps, so it is not R. Thus the first central non-L block still exists at the same prefix boundary. The last central non-R block stays as before unless T was last in C, in which case the merged block is the new last central non-R block. Both endpoint counts remain unchanged and f=s.

Finally suppose T=(1,b) is first in C, and let U be the sequence of blocks following T. Consider two moves:
1. Delete one V in T; the modified T=(1,b−1) is L, so by (1) the new f is |A|+1+f(U).
2. Delete the unique H of T. If A is empty, strip the resulting initial V-run of length b. If A is nonempty, merge that run into the last block of A, which stays L because b is even. Thus by (1) the new f is |A|+f(U).

Both moves delete an odd number of steps (one, or 1+b in the stripping case). They therefore give even-length words, and exactly one of the displayed f values is even. This concludes Case II and the lemma.

### 3. Induction and an optimal move

Induct on word length, with the empty position losing. An odd-length word has a smaller even-length successor with f even by the lemma, so it is winning by induction. An even-length word with odd f has a parity-preserving move to f−1 even, making it winning. An even-length word with even f has only odd-length successors or parity-preserving successors with odd f; by induction all of these are winning, so the position is losing. This also gives a constructive winning move in every winning position.
