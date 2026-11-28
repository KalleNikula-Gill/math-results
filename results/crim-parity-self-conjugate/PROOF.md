# Winning parity self-conjugate partitions in CRIM

**Theorem.** A parity self-conjugate partition is winning in normal-play CRIM if and only if it is a defined stack of odd self-conjugate hooks around the single cell $[1]$. A stack with no surrounding hooks means $[1]$. This proves [Bašić–Gottlieb–Krnc, Conjecture 9](https://arxiv.org/html/2606.16828v1#S5.SS1).

**Lean status:** Not formalized in Lean.

Write $\lambda'$ for the conjugate and pad both partitions with zeros. Parity self-conjugacy means $\lambda_j\equiv\lambda'_j\pmod 2$ for every $j$. Subtracting adjacent congruences shows that the number of rows of width $j$, namely $\lambda'_j-\lambda'_{j+1}$, and the number of columns of height $j$, namely $\lambda_j-\lambda_{j+1}$, have the same parity.

Use the [boundary outcome rule](../crim-even-rank/PROOF.md), with $k$ blocks $(a_i,b_i)$, initial L run of length $\ell$, and terminal R run of length $r$. Conjugation reverses the blocks and swaps their exponents. The length $\ell$ is the longest initial segment of widths $1,2,\ldots$ each with odd row multiplicity; $r$ is the analogous length for columns. Thus $\ell=r$. The boundary length is even since $\lambda_1\equiv\lambda'_1\pmod 2$. Hence the partition is winning exactly when $\min(k,2\ell)$ is odd. Equivalently, $k$ is odd and the two runs cover all the blocks.

In this case every $a_i$ and $b_i$ is odd. The set of distinct row widths is exactly the support of the odd row multiplicities; the set of distinct column heights is exactly the support of the odd column multiplicities. The supports coincide. Taking successive differences in their increasing enumerations gives $a_i=b_{k+1-i}$, proving that the partition is self-conjugate. Its side length is odd as a sum of $k$ odd exponents.

The runs cover and have equal length, so their middle block is both L and R, necessarily $(1,1)$. If $k>1$, remove the outer hook, consisting of the top row and the leftmost column. This strips exactly the first and last blocks: $a_1=1$ means the bottom rows disappear upon removing the first column, and $b_k=1$ means the greatest width's increment disappears upon removing the top row. The interior word is self-conjugate, still covered by the two runs, and has odd block count $k-2$. The original partition is exactly the stack of its outer odd self-conjugate hook with this interior: add one to the interior row widths, append the required width-one rows, and restore the top row. Continue until the sole block $(1,1)$ remains.

Conversely, begin with $[1]$, whose word is covered with one block. If a covered self-conjugate interior has odd side $m$ and odd block count, stacking it into an odd self-conjugate hook of side $s$ requires $m\le s-1$. Thus $s-1-m$ is positive and odd. The new word is the original word with a left block $(1,s-1-m)$ and right block $(s-1-m,1)$. It remains self-conjugate, covered, and odd in block count. It is therefore winning. The empty diagram is losing and is not of the stated form.
