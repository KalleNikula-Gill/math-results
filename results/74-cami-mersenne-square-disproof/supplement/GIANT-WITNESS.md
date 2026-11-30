# A 1,626-digit prime for the \(h=1279\) clause

An even larger compact literal counterexample is the prime
\[
 \boxed{1959^2\,2^{4100}(2^{1279}-1)-1}.
\]
Here \(k=1959\cdot2^{2050}=6\cdot1306\cdot 2^{2048}\).
Its decimal expansion starts **66744509919762955417** and ends
**44882820534734159871**. The exact SHA-256 of its decimal expansion,
without a newline, is
**966abf10d2a71d178d504f8a10680994b077f68aac33629ec28ffaca2eb7afed**.

Write this number as \(N\) and choose \(D=11\) and \(a=1\) in the
norm-one certificate. This time it suffices to use only the
power of 2 in \(N+1\). The verifier checks
\[
 \alpha^{N+1}=1,\qquad
 \gcd(N,x-1,y)=1,\qquad
 x+y\sqrt D=\alpha^{(N+1)/2}\bmod N .
\]
For every prime \(p\mid N\), the reduction of \(\alpha\) therefore
has order dividing \(N+1\) but not \((N+1)/2\). Its order must
contain the entire factor \(2^{4100}\) of \(N+1\). The order is
at most \(p+1\), so \(p\ge 2^{4100}-1>\sqrt N\), proving
primality. Run **python3 verify.py large_square_certificate.json**
to replay. The independent exact output is in **verify_large_square.log**.
