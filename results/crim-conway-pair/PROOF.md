# The Conway pair (0,1) in CRIM

**Theorem.** A CRIM position has Conway pair $(0,1)$ exactly when it is empty or an even-by-even hook. This resolves the nonempty case of [Bašić–Gottlieb–Krnc, Conjecture 6](https://arxiv.org/html/2606.16828v1#S5). The published wording must exclude the empty position, which also has pair $(0,1)$ under the source paper's terminal convention.

**Lean status:** Not formalized in Lean.

Use the [normal-play boundary criterion](../crim-even-rank/PROOF.md), including its notation for the initial L run, terminal R run, number of blocks $k$ and peel count $f$. Write A for the common block $(1,1)$. A block belonging to just one of L and R is L-only or R-only. Call a word full if $f=k$, or blocked otherwise. In a blocked word, the core is the nonempty interval between its L and R runs. A peel decrements $f$ by one without changing fullness. The only parity-preserving moves are peels.

Let $m(W)$ denote the misère Sprague–Grundy value, given by $m(\varnothing)=1$ and the mex of the option values on nonempty words. An even-by-even hook is a two-block word with the first block L and second R; its Conway pair is $(0,1)$ by Theorem 19 of the source paper. The normal-play criterion says that value zero requires even word length. It thus suffices to exclude all other nonempty even words from having misère value one.

## Misère value zero

Define $\mu(W)=f(W)+\mathbf{1}_{f(W)=k}$. We first prove that $m(W)=0$ exactly when the word and $\mu(W)$ are both even.

For an odd word write $W=ACB$ temporarily using $A,B$ for the L and R runs and $C$ for the core; $C$ is nonempty with some odd block. Put $s=|A|+|B|$ in blocks. If $s$ is odd, take $A$ nonempty by transposition and delete a $V$ from its last block $(1,b)$. If $b\ge3$, the altered block belongs to neither type, leaving a blocked word of peel count $s-1$. If $b=1$, merging its $H$ into the first core block decreases the left run by one without increasing the right run, except when $C$ was a single block $(a,1)$ with even $a$. In that case the merge makes the block R, so the result is full with $k=s$ odd. In each case the successor is even with even $\mu$.

If $s$ is even and the core has an odd block with both exponents at least two, decrement the odd exponent; the block remains neither L nor R, and the successor is blocked with $f=s$. In the other case, use transposition to select an odd thin block $T=(1,2t)$ in the core. If it is not first in the core, delete its $H$: merging the even $V$ run into the preceding core block preserves that block's L eligibility and makes it non-R, leaving a blocked word with $f=s$. If $T$ starts the core, let $U$ be the suffix after $T$. Delete a $V$ from $T$ to make it L, or delete its $H$ to add an even $V$ run to the last block of $A$ or strip that run if $A$ is empty. The resulting even words have specified L prefixes of lengths $|A|+1$ and $|A|$, respectively, followed by the same $U$. The peel counts differ by one, and fullness in each case is equivalent to fullness of $U$. Hence one successor has even $\mu$.

Every odd word thus has an even successor with even $\mu$. On an even word, a peel decreases $\mu$ by one, and a peel exists whenever $f>0$. A nonempty even word with odd $\mu$ always has $f>0$. Starting with $\mu(\varnothing)=1$ and $m(\varnothing)=1$, induction on word length proves the zero rule: odd words have a zero-valued option, even words with odd $\mu$ can peel to a zero-valued option, and even words with even $\mu$ have no zero-valued option.

## Odd words of misère value one

We classify these simultaneously with the exclusion of nonempty even nonhooks in the next section, by induction on word length. Every odd word has a zero-valued option by the zero rule. Thus its misère value is one exactly when none of its options has value one. Let $i,j$ be its L and R run lengths.

**Test I.** If the core has at least two blocks or consists of one block with both exponents at least two, its value is one exactly when $i+j$ is even. For odd $i+j$, peel an end to leave the same core and even run sum, which has value one by induction. For even $i+j$, all peel options have odd run sum and so do not have value one. An even value-one option would be empty or an even-by-even hook by the even half of the induction. It cannot be empty. A hook has two blocks and one move drops at most one block, so only two or three pre-move blocks are relevant. With a core of at least two blocks and even run sum this forces zero exterior blocks. A move in the two-block case cannot correct both wrong end types while retaining both blocks, and a merge or drop from three blocks leaves at least one wrong end intact. With a thick singleton core the only relevant counts are one or three. No move increases the block count; a move lowering it from three either preserves the thick block or merges it while keeping both exponents at least two. Neither produces a hook. This establishes the test.

**Test II.** Otherwise transpose as needed so the core is $(1,2t)$. Let $e=1$ if $t\ge2$ and $e=0$ otherwise. When $j>0$, let $q=1$ if the first R block is R-only and $q=0$ if it is A. Denote the indicator of value one by $u(i,j)$. The base entries are:

| $(i,j)$ | $(0,0)$ | $(0,1)$ | $(1,0)$ | $(0,2)$ | $(1,1)$ | $(2,0)$ |
| --- | --- | --- | --- | --- | --- | --- |
| $u(i,j)$ | $0$ | $0$ | $e$ | $q$ | $0$ | $1-e$ |

The naked core can move to empty. With one R after it, decrement its $V$ exponent to form a hook. With one L before it, the only way to obtain a two-block even hook is to change the core to $(1,1)$, possible exactly when $t=1$; the peel gives the naked core, which is not value one.

With two R blocks after the core, a hook can only arise by stripping the core or merging the first R into it through deletion of that R's sole $H$. Stripping leaves a hook just when the first R is A; merging by the stated deletion also requires A and then gives a hook. Other merges or drops retain the core as a non-L first block. The right peel gives $(i,j)=(0,1)$, not value one. With one L and one R, deleting the core's $H$ merges its even $V$ run into the L and gives a hook. With two Ls before the core, there is no even hook option: merging the core into the preceding L leaves a last block not R; merging an $H$ run into the core makes it thick; changing the other blocks leaves the core non-R or is a peel. The peel gives $(1,0)$, yielding the complementary entry.

For $i+j\ge3$, a move from at least four blocks cannot reach empty or a two-block hook. Thus the even options do not have value one by induction, and $u(i,j)$ is one exactly when both existing peel predecessors, $(i-1,j)$ and $(i,j-1)$, have indicator zero. When at least one R remains, $q$ stays unchanged under peeling. This rule and the base table imply:
- For $e=0$ and $i>j$, $u(i,j)=1$ exactly for even $i+j$. For even $i+j$ the difference $i-j$ is at least two, and both existing predecessors remain strictly below the diagonal with odd sum. For odd $i+j$ the predecessor with smaller $j$ is strictly below the diagonal with even sum when $j>0$; when $j=0$ use the predecessor with smaller $i$, except for the base $(1,0)$.
- $u(3,3)=1$ for $e=0,q=1$: its predecessors $(3,2)$ and $(2,3)$ both vanish by the recurrence and base table.
- For $q=0$, $u(0,3)=u(1,4)=1$ for either value of $e$. In fact $u(0,2)=0$, so $u(0,3)=1$, $u(0,4)=0$, and $u(1,3)=0$, giving $u(1,4)=1$.

## Even nonhooks do not have misère value one

Take an even nonempty nonhook and assume the classification for all shorter words. If $\mu$ is even its value is zero. Otherwise we find an odd option of misère value one, which excludes one from its mex.

**Blocked case.** The run sum $s=f$ is odd. Transpose if necessary to obtain a nonempty initial L run, then delete a $V$ from its last block. If it is L-only, the block becomes odd and neither L nor R, enlarging the core, so Test I applies with even run sum $s-1$. If it is A, its $H$ merges into the first core block and the left run decreases by one. The right run could increase only for a core consisting of a single block $(a,1)$ with even $a$, which would make the original word odd. Thus the right run does not change. A singleton core originally had even length and was neither L nor R, so it has both exponents at least two and stays thick. A larger core stays the same size. Again Test I applies.

**Full case.** Now $k$ is even, since $\mu=k+1$ is odd. All L-only blocks precede all R-only blocks. If the last L-only block is at index $L\ge4$, delete the sole $H$ of block $L-2$. Its $V$ run merges into the preceding L block, giving an odd block that belongs to neither type. This merged block and the original blocks $L-1,L$ make a three-block core; everything later is R, and block $L$ itself is non-R. The new $f=(k-1)-3=k-4$ is even, so Test I applies. Transpose to handle a first R-only block at index at most $k-3$.

In the remaining cases L-only blocks lie within the first three positions, and R-only blocks within the last three. For $k\ge10$ the two blocks at indices $p-1,p$, with $p=k/2+2$, are both A. Delete the $H$ of block $p$, creating the thin core $(1,2)$ with $i=p-2>j=k-p$ and even $i+j=k-2$. Test II applies. For $k=8$, merge blocks 4 and 5 by deleting the $H$ of block 5 if block 6 is R-only: this gives $i=j=3,e=0,q=1$. If block 6 is A, instead merge blocks 5 and 6 by deleting the $H$ from block 6; this gives $i>j$ and even run sum. Both options have value one by Test II.

For $k=6$ the first three blocks are L and the last three R. Delete a $V$ from block 2:
- If blocks 2 and 3 are both L-only, the altered block begins a two-block core with $f=4$.
- If block 2 is L-only and block 3 is A, the resulting thin core has $i=1,j=4,q=0$.
- If block 2 is A and block 3 is L-only, the merge produces a thick odd singleton core with $f=4$.
- If both are A, the merge gives core $(2,1)$, transposing to $i=3,j=1,e=0$.

For $k=4$, if the last L-only block is at index 3, delete one $V$ from block 2. This creates a two-block core or a thick singleton core according as block 2 is L-only or A, with $f=2$. Transpose if the first R-only block is at index 2. Otherwise the first two blocks are L and the last two R. Delete a $V$ from block 1. If the first two are both L-only the new core has two blocks with $f=2$; if they are L-only then A, the thin case has $i=0,j=3,q=0$; if they are A then L-only, the merge makes a thick singleton with $f=2$; if both are A, the merge gives $(2,1)$, transposing to $i=2,j=0,e=0$. In each of the cases for $k=4,6$, Test I or II gives value one.

Finally, a two-block full nonhook can be transposed so that its first block is L and its last block L-only. Delete a $V$ from the first block. If it is A, the merge makes a thick odd singleton. If it is L-only, the result has a two-block core and $f=0$. Both options have value one by Test I.

This completes the even half of the joint induction; the already known even hooks and empty word provide the exceptions. The normal-play parity requirement then gives the claimed Conway-pair classification.
