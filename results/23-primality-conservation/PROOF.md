# Primality conservation for sums of squares

**Theorem.** Every prime \(q>3\) can be written as a sum of at least two positive squares, not all 1, whose corresponding fourth powers sum to a prime. In fact the positive integers admitting this representation are exactly \(q\ge5\) with \(\gcd(q,6)=1\).

This proves the [primality-conservation conjecture in OEIS A126769](https://oeis.org/A126769/internal). It does not address bounded length or distinct summands.

## Reduction to a short interval in a residue class

If \(p\) is prime, \(p\equiv q\pmod {12}\), and \(q<p\le U(q):=q+12\lfloor q/4\rfloor\), take \(j=(p-q)/12\) copies of 2 and \(q-4j\) copies of 1. The latter number is positive because \(q\) is odd. Both types occur. The square sum is \(4j+(q-4j)=q\), and the fourth-power sum is \(16j+(q-4j)=p\).

## The unbounded range

Bennett, Martin, O’Bryant, and Rechnitzer, [Explicit bounds for primes in arithmetic progressions](https://arxiv.org/abs/1802.00085), give the unconditional estimate
\[
\left|\theta(x;m,a)-\frac{x}{\varphi(m)}\right|
 <\frac{x}{160\log x}\quad (3\le m\le10^5,\ (a,m)=1,\ x\ge8\cdot10^9)
\]
for \(\theta(x;m,a)=\sum_{p\le x,\,p\equiv a\bmod m}\log p\). Apply it at \(q\) and \(2q\) with \(m=12\), \(a\equiv q\) and \(\varphi(12)=4\). For \(q\ge8\cdot10^9\) this yields
\[
\theta(2q;12,a)-\theta(q;12,a)>q/4-3q/160>0.
\]
Thus there is a prime in the required residue class in \((q,2q]\). The upper endpoint satisfies \(2q\le4q-9\le U(q)\) here.

## Exact finite bridge

For each residue \(a\in\{1,5,7,11\}\), the included [certificate](finite_certificate.txt) contains an increasing chain of primes of residue \(a\). Its first number is the least integer \(\ge5\) in that residue, respectively 13, 5, 7, or 11, and its last number is at least \(8\cdot10^9\). Adjacent entries \(s,s'\) satisfy \(s'\le U(s)\). For any \(q\equiv a\) below the cutoff, choose consecutive entries \(s\le q<s'\). Monotonicity of \(U\) gives \(q<s'\le U(s)\le U(q)\).

Run `python3 root_verify.py` to check the fixed certificate independently using trial division by sieved primes. The included generator is an alternative replay. No probabilistic tests are used.

Finally, any nontrivial representation with at least two terms has square sum \(q\ge5\) and fourth-power sum \(p>q\). Each \(k^4-k^2\) is divisible by 12: modulo 3 use \(k^2\equiv0,1\), and modulo 4 use \(k^2\equiv0,1\). Therefore \(p\equiv q\pmod {12}\), so if \(2\) or \(3\) divides \(q\), then \(p>5\) is composite. This proves the stated characterization.
