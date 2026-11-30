# The odd-prime two-digit carry conjecture

**Theorem.** For every integer \(N>78\) there is an odd prime \(p\) such that the last two base-\(p\) digits of \(N\) sum to at least \(p\).

This is the explicit conjecture recorded in [OEIS A094960](https://oeis.org/A094960/internal) and posed by Max Alekseyev in [this MathOverflow question](https://mathoverflow.net/questions/499750/existence-of-an-odd-prime-p-such-that-the-sum-of-last-two-base-p-digits-is-a). The proof uses a published explicit bound on Chebyshev's theta function and an included exact integer computation for the remaining finite range. The key step is that near \(\sqrt N\), bad odd primes have disjoint real intervals, each of which has to contain an integer.

## 1. An injective bound on the number of bad primes

Fix \(N>78\) and let \(t=\lfloor\sqrt N\rfloor\). Write \(g_N(x)=x+N/x\). For an integer \(p>t+1\), one has \(p-1>\sqrt N\), so \(g_N\) is strictly increasing at and above \(p-1\). Also \(p^2>N\). Writing \(q=\lfloor N/p\rfloor\), the two digits are \(q\) and \(N-pq\). Their sum is at least \(p\) exactly when \(N\ge(q+1)(p-1)+1\), or equivalently
\[
\left\lfloor \frac{N-1}{p-1}\right\rfloor>\left\lfloor\frac Np\right\rfloor.
\]
To see precisely when this fails, the closed interval \([g_N(p-1),g_N(p)]\) contains an integer exactly when
\[
\left\lceil \frac N{p-1}\right\rceil-1
\le \left\lfloor\frac Np\right\rfloor.
\]
The left-hand side equals \(\lfloor (N-1)/(p-1)\rfloor\). Thus the interval contains an integer exactly when \(p\) fails the digit condition. The closed endpoints include the divisibility cases without an exception.

Now take all odd primes \(p\) with \(t+1<p\le b\), for an integer \(b\ge t+2\). Their intervals are pairwise disjoint: any two odd primes differ by at least two and \(g_N\) is strictly increasing on \([t+1,b]\). All the intervals lie in \([g_N(t+1),g_N(b)]\). Its length is at most \((b-t)^2/b\), since \(N\ge t^2\) and
\[
\begin{aligned}
g_N(b)-g_N(t+1)
 &\le g_{t^2}(b)-g_{t^2}(t+1)\\
 &\le g_{t^2}(b)-g_{t^2}(t)
 =\frac{(b-t)^2}{b}.
\end{aligned}
\]
The first inequality follows from the negative coefficient of \(N\) in the difference, the second from monotonicity starting at \(t\). A closed interval of length \(D\) contains at most \(1+\lfloor D\rfloor\) integers. Thus a sufficient condition, uniform over every integer \(N\) with \(\lfloor\sqrt N\rfloor=t\), is
\[
\pi(b)-\pi(t+1)>1+\left\lfloor \frac{(b-t)^2}{b}\right\rfloor. \tag{1}
\]

## 2. All large bins

We use Broadbent, Kadiri, Lumley, Ng and Wilk, [Sharper bounds for the Chebyshev function θ(x)](https://arxiv.org/abs/2002.11068), Theorem 1 and Table 15, \(k=2\), row \(\log(10^6)\):
\[
 |\theta(y)-y|<0.32309\,y/(\log y)^2
 <y/(3(\log y)^2) \quad (y>10^6).
\]
Here \(\theta(y)=\sum_{p\le y}\log p\), and all logarithms are natural.

Let \(t\ge10^6\), set \(L=\log t\), \(a=t+1\), \(H=\lfloor t/(4L)\rfloor\), \(b=t+H\). Then \(a+b\le3t\) and \(\log b<2L\). The theta estimate gives
\[
\theta(b)-\theta(a)>\frac{t}{4L}-2-\frac{t}{L^2}
>\frac{t}{6L}.
\]
Indeed \(L>13\) and \(2L/t\le28/10^6<1/156=1/4-1/13-1/6\), using monotonicity of \((\log t)/t\). Consequently
\[
\pi(b)-\pi(a)>\frac{t}{12L^2}
>1+\frac{t}{16L^2}\ge1+\left\lfloor\frac{H^2}{b}\right\rfloor.
\]
The strict middle inequality is \(t/(48L^2)>1\), which holds at \(10^6\) because \(\log(10^6)<14\), and holds thereafter by monotonicity. This proves (1) for every \(t\ge10^6\).

## 3. Finite verification

Run `python3 verify_finite.py`. The checker uses an Eratosthenes sieve through \(1{,}025{,}000\). It directly tests the digit condition for every \(79\le N\le 1{,}795{,}599=1340^2-1\) using only the sieved odd primes at most 131. For each \(1340\le t\le10^6\) it verifies the exact integer inequality (1) at \(b=t+\lfloor t/40\rfloor\), so each such test covers the entire bin \([t^2,(t+1)^2-1]\). The two finite checks and the analytic tier have no gap. The included program makes no probabilistic primality tests or floating-point comparisons. This is a full computer-assisted proof of the stated conjecture, not a claim about the stronger condition where both digits exceed \(p/2\).
