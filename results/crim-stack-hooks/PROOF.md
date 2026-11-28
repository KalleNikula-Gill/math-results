# Stacking a losing CRIM partition into a losing hook

**Theorem.** Let $\lambda$ and the hook $\Gamma_{r,c}$ be losing normal-play CRIM positions. If the stack $\Gamma_{r,c}\lhd\lambda$ is defined, it is losing. This proves [Bašić–Gottlieb–Krnc, Conjecture 8](https://arxiv.org/html/2606.16828v1#S5.SS1).

**Lean status:** Not formalized in Lean.

Use the [boundary outcome rule](../crim-even-rank/PROOF.md). A losing position has even boundary length and even peel count. A nonempty losing hook has $r,c\ge2$ and $r\equiv c\pmod 2$, by Theorem 19 of the source paper.

Write $\lambda=[\lambda_1,\ldots,\lambda_m]$, where $m>0$, and put $w=\lambda_1$. Definedness requires $m\le r-1$ and $w\le c-1$; the stack has rows

$$
[c,1+\lambda_1,\ldots,1+\lambda_m,1^{r-1-m}].
$$

Its dimensions are $r$ and $c$, so the boundary length is even. Since $\lambda$ is losing, $m\equiv w\pmod 2$.

If $r\not\equiv m\pmod 2$, then a bottom width-one block, when present, has even multiplicity $r-1-m$ and cannot peel. If absent, the initial width is at least two and again the left end cannot peel. If $c>1+w$, the terminal width increment $c-1-w$ is even, preventing a right peel. If equality holds, the top row joins the shifted widest group and the terminal multiplicity is at least two, also preventing a right peel. The stack has peel count zero.

If $r\equiv m\pmod 2$, then $r-1-m$ and $c-1-w$ are both odd and nonnegative, hence positive. The stack word consists of a left-peelable block $(1,r-1-m)$, the original word of $\lambda$, and a right-peelable block $(c-1-w,1)$. Peel the two added blocks, then continue with any maximal peel sequence for $\lambda$. Every maximal sequence has the same length, so the stack has the even peel count $2+f(\lambda)$.

In either case the stack is losing. If the empty partition is allowed inside a hook, it leaves the hook unchanged.
