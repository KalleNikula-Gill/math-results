# Melds of losing thick hooks in CRIM

**Theorem.** Every meld of finitely many losing thick hooks is losing in normal-play CRIM. This proves [Bašić–Gottlieb–Krnc, Conjecture 7](https://arxiv.org/html/2606.16828v1#S5.SS1).

**Lean status:** Not formalized in Lean.

Use the [boundary outcome rule](../crim-even-rank/PROOF.md): a position is losing precisely when its boundary length and peel count are both even. In that notation, L means a block $(1,b)$ with $b$ odd, and R means a block $(a,1)$ with $a$ odd.

For partitions $\mu=[\mu_1,\ldots,\mu_s]$ and $\lambda=[\lambda_1,\ldots,\lambda_t]$, their meld has rows

$$
[\mu_1+\lambda_1,\ldots,\mu_1+\lambda_t,\mu_1,\ldots,\mu_s].
$$

Its boundary word is the concatenation of the boundary words of $\mu$ and $\lambda$ in that order: the lower rows are unchanged, and the upper rows are the widths of $\lambda$ shifted by the greatest width of $\mu$, preserving successive increments and multiplicities.

A thick hook $[c^a,b^{r-a}]$ has $c>b\ge2$ and $r>a\ge2$. Its first block has first exponent $b\ge2$ and hence is not L. Its last block has second exponent $a\ge2$ and hence is not R. Every losing thick hook has even boundary length, so a concatenation of their words also has even length. Its first block is not L and its last is not R, giving peel count zero. It is therefore losing. The empty meld is also losing.
