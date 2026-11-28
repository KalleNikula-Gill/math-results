# An exact outcome rule for CRIM

**Theorem.** In normal-play Column–Row Impartial Merge (CRIM), every losing partition has even Dyson rank. More precisely, the boundary word of a losing partition has even length and an even peel count, as defined below. This proves [Bašić–Gottlieb–Krnc, Conjecture 1](https://arxiv.org/html/2606.16828v1#S5).

**Lean status:** Not formalized in Lean.

## Boundary words and peels

List the distinct positive row widths in increasing order. Let $a_i$ be the increment to the $i$th width from its predecessor (or from zero), and let $b_i$ be the multiplicity of that width. The boundary is the word

$$
W=H^{a_1}V^{b_1}\cdots H^{a_k}V^{b_k},
\qquad a_i,b_i\ge 1.
$$

The $i$th block is $(a_i,b_i)$; the empty diagram has the empty word. The counts of $H$ and $V$ equal the largest width and number of rows. The parity of their absolute difference, the Dyson rank, equals the parity of the word length.

A move deletes one letter and strips any resulting initial $V$ run or terminal $H$ run. Deleting a row decrements its width's $V$ multiplicity, merging adjacent $H$ runs if that $V$ run disappears. If the last $V$ run disappears, the new terminal $H$ run is stripped. Deleting a column decrements the $H$ increment whose interval contains that column: all rows that reach the column lose one cell. If that $H$ run disappears, adjacent $V$ runs merge; at the beginning of the word the resulting initial $V$ run represents zero-length rows and is stripped.

A block is L if $a=1$ and $b$ is odd, and R if $b=1$ and $a$ is odd. Let $\ell$ and $r$ count the initial L run and terminal R run. Define the peel count $f(W)=\min(k,\ell+r)$, with $f=0$ on the empty word.

The only parity-preserving moves are removing the initial $H$ of an L block at the left end, or the final $V$ of an R block at the right end. Each removes its whole block, since parity preservation requires stripping an odd number of letters in addition to the deleted letter. Call these moves peels. If the two runs do not cover the word, the initial and terminal runs peel independently until the same nonempty core remains. If the runs cover the word, an eligible removal preserves this cover on the remaining blocks, so all $k$ are peeled. Thus every maximal peel sequence has length $f(W)$, and each peel decreases $f$ by one. Transposition reverses the word and exchanges $H$ and $V$, and therefore swaps L and R.

## Odd words have a move to an even word with even peel count

Write an odd word as $ACB$, where $A$ and $B$ are the initial L run and terminal R run. These runs consist of even-length blocks, so $C$ is nonempty, starts with a non-L block, ends with a non-R block, and contains an odd-length block. Set $s=|A|+|B|$, counting blocks.

**If $s$ is odd**, transpose if necessary so $A$ is nonempty. Examine its last block $(1,b)$. For $b\ge 3$, remove a $V$ there. This block becomes neither L nor R; the new peel count is $s-1$.

For $b=1$, remove that $V$, merging the last block's $H$ into the first core block $(a,b')$. The new $(a+1,b')$ is not L. The terminal run is unchanged unless the original core was a single block $(a,1)$ with even $a$, which becomes R. In this exceptional case, instead delete an $H$ from the original core block. That makes it R, so the original $s$ end blocks and the altered core block now cover the word, with peel count $s+1$. All the moves just used delete exactly one letter.

**If $s$ is even**, choose an odd-length core block $(a,b)$. If $a,b\ge2$, decrement the odd exponent, which was at least three. The changed block is still neither L nor R, so $f=s$.

Otherwise, by transposition take the chosen block to be $T=(1,b)$ with positive even $b$. If it is not the first core block, delete its $H$. Its $V$ run merges into the preceding core block, preserving that block's L eligibility while making it non-R. The core still starts non-L and ends non-R, so $f=s$.

If $T$ is the first core block, call the suffix after it $U$. Deleting one $V$ from $T$ leaves $|A|+1$ specified L blocks followed by $U$. Deleting its $H$ instead adds an even $V$ run to the last L block of $A$, preserving its type, or strips that run if $A$ is empty. The second outcome has $|A|$ specified L blocks followed by $U$. The two outcomes are even. Prefixing $U$ by $j$ L blocks adds exactly $j$ to its peel count, since a maximal peel sequence can remove the prefix before processing $U$. Thus the two outcomes have opposite peel-count parity, and one has even peel count.

## Induction

Induct on word length. The empty position is losing with $f=0$. Odd words are winning by the moves just proved and induction. From an even word every parity-changing move then leads to a winning position, whereas a parity-preserving move leads to another even word with peel count decremented by one. Such a move is available exactly when $f>0$. By induction an even word is losing exactly when $f$ is even.
