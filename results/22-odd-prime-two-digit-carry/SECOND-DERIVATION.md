# The last-two-base-digits conjecture (OEIS A094960)

**Theorem.** For every integer \(N>78\), there is an odd prime \(p\) such that
\[
 (N\bmod p)+(\lfloor N/p\rfloor\bmod p)\ge p.
\]
The number 78 itself has no such prime.

The proof uses the explicit Chebyshev bound of S. Broadbent, H. Kadiri, A. Lumley, N. Ng and K. Wilk, *Sharper bounds for the Chebyshev function* \(\theta(x)\), [arXiv:2002.11068](https://arxiv.org/abs/2002.11068), Table 15 (row \(\log(10^6)\)). We only need its weaker consequence
\[
 |\theta(x)-x|<x/(\log x)^2\qquad(x>10^6).
\]
All remaining finite checks use [verify_full_cutoff.py](verify_full_cutoff.py), which requires only standard Python, uses exact integers, and takes about one second.

## A prime-counting criterion uniform in the square-root bin

Write \(t=\lfloor\sqrt N\rfloor\), and for real \(x>\sqrt N\) put
\(g_N(x)=x+N/x\). Let \(p>t+1\) be a prime, and write \(N=pq+r\) with
\(0\le r<p\). Since \(p>\sqrt N\), we have \(0\le q<p\). Thus the
two-digit inequality at \(p\) is equivalent to
\[
 r+q\ge p
 \quad\Longleftrightarrow\quad N>(p-1)(q+1)
 \quad\Longleftrightarrow\quad
 \lceil g_N(p-1)\rceil>\lfloor g_N(p)\rfloor.
\]
For the last step, \(\lfloor g_N(p)\rfloor=p+q\), and
\(N/(p-1)>q+1\) is equivalent to \(\lceil N/(p-1)\rceil\ge q+2\).

The prime consequently **fails** exactly when the closed interval
\([g_N(p-1),g_N(p)]\) contains an integer. The function \(g_N\) is
strictly increasing on \([t+1,\infty)\). Distinct odd primes differ by
at least two, so their closed intervals are pairwise disjoint. In
particular each failing prime \(t+1<p\le b\), for an integer \(b>t+1\),
uses a different integer in \([g_N(t+1),g_N(b)]\).

The length of that large interval is
\[
 (b-t-1)+N(1/b-1/(t+1))
 \le g_{t^2}(b)-g_{t^2}(t+1)
 \le g_{t^2}(b)-2t
 =\frac{(b-t)^2}{b},
\]
where the first inequality is because \(N\ge t^2\) and the coefficient of
\(N\) is nonpositive, and the second is AM–GM. An interval of length
\(u\) contains at most \(1+\lfloor u\rfloor\) integers. Therefore
\[
 \pi(b)-\pi(t+1)>1+\left\lfloor\frac{(b-t)^2}{b}\right\rfloor
 \tag{1}
\]
guarantees a desired prime simultaneously for every
\(t^2\le N<(t+1)^2\), provided that \(t\ge2\).

## All large square-root bins

Let \(t\ge 10^6\) be an integer, let \(k=\lceil\log_2 t\rceil\), and set
\(h=\lfloor t/(2k)\rfloor\), \(a=t+1\), and \(b=t+h\). Thus
\(k\ge20\), \(b>a>10^6\), and \(t>2^{k-1}\). The elementary bounds
\(0.69<\log2<0.70\) imply
\[
 \log t\ge 0.6555k,\qquad
 \log b\le 0.70k+\frac1{2k}<0.71k,
 \qquad
 b+a\le (2+1/k)t .
\]
The first uses \(k-1\ge19k/20\), the second uses
\(\log(1+u)\le u\), and the third uses \(1\le t/(2k)\).
With the explicit Chebyshev bound and
\((2+1/20)/(0.6555)^2<5\), this gives
\[
 \theta(b)-\theta(a)>h-1-\frac{b+a}{(\log t)^2}
 > \frac{t}{2k}-2-\frac{5t}{k^2}
 \ge\frac{t}{4k}-2.
\]
Here the middle strict inequality uses \(h\ge t/(2k)-1\) and the
strict upper bound for the error. For \(k\ge20\) one has
\(2^{k-1}\ge100k^2\), by the first value \(k=20\) and induction.
Consequently \((29/400)t/k>0.71k+2\), which is exactly what is needed for
\[
 \frac{t}{4k}-2>0.71k\left(1+\frac{t}{4k^2}\right)
 \ge \log b\left(1+\frac{h^2}{b}\right).
\]
As \(\theta(b)-\theta(a)\le\log b\,[\pi(b)-\pi(a)]\), criterion (1)
follows. This settles every \(N\) with \(\lfloor\sqrt N\rfloor\ge 10^6\).

## Exact finite checks

Run `python3 verify_full_cutoff.py` in this proof's directory:

```
direct 79..999999: PASS; max least prime 73 at 383526; 78 fails
root bins 1000..1000000: PASS; minimum strict margin 1 at 1128
```

The script first builds an ordinary Sieve of Eratosthenes. For
\(79\le N<10^6\) it tries odd primes until it obtains the asserted pair
of digits. It directly checks that none of the odd primes \(p\le78\)
works for 78, and primes exceeding 78 cannot work. For each
\(1000\le t\le10^6\) it tests (1) using exact cumulative prime counts and
\(b=t+\lfloor t/(2\lceil\log_2 t\rceil)\rfloor\). This covers the
remaining \(N\). In the finite check, \(\lceil\log_2 t\rceil\) is the
binary bit length of \(t-1\); no numerical logarithms or unproved
primality tests are used.
