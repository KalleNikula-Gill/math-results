# Sharp four-step examples, with exact prime certificates

In the notation of the main proof, take
\[
B=10^{50},\qquad F=10^{40},\qquad
A=1000000093F,\qquad t=1127610939F-1,
\]
and let the initial middle digit be \(9\), with right block \(t-A\). The starting number is \(n_0=(10B-1)A+9B+t\). The next four numbers are obtained by the explicit forms in the main proof. All five are 101-digit primes. The following output is twice the last, so the example is sharp. The full decimal integers and exact witness parameters are in struct_101.json.

The plain Python replay (no packages, installs or downloads) checks each rotation literally from digit strings. For the five primes it uses the following deterministic certificate; probable-prime screening was used only to find the example.

## Prime certificate using a large known factor of \(N+1\)

Here \(F\mid N+1\) by the chosen decimal blocks, and \(F=2^{40}5^{40}\). In the ring
\[
R=(\mathbb Z/N\mathbb Z)[i]/(i^2+1)
\]
consider \(z=(v+i)/(v-i)\), with \(v=4,8,4,4,6\) for the five numbers in order. This is well-defined because \(\gcd(v^2+1,N)=1\). It has norm one. The exact modular tests are \(z^{N+1}=1\), and if \(z^{(N+1)/q}=a+bi\), then \(\gcd(a-1,b,N)=1\) for each \(q\in\{2,5\}\).

For any prime \(r\mid N\), reduce into \(\mathbb F_r[i]\); \(r\) is odd since \(F\) is even. If \(-1\) is a square modulo \(r\), the ring splits as \(\mathbb F_r\times\mathbb F_r\) and the norm-one element has components \(w,w^{-1}\). Its order divides \(r-1\). If \(-1\) is a nonsquare, the ring is \(\mathbb F_{r^2}\), Frobenius is conjugation, and norm one gives \(z^{r+1}=1\). In either case the modular tests ensure the order divides \(N+1\) but not \((N+1)/q\) for either \(q\). Thus \(F\) divides the order, and \(r\equiv\pm1\pmod F\).

The remaining compositeness test is an integer square check. We verify \(N<(F-1)^3\). Since every prime divisor is at least \(F-1\), if \(N\) is composite it must be the product of exactly two prime factors, counting multiplicity. As \(N\equiv-1\pmod F\) and \(F>2\), the signs of the two factors must be opposite, so
\[
N=(uF+1)(vF-1),\qquad
\frac{N+1}{F}=uv F+(v-u).
\]
Each factor is at most \(N/(F-1)\), so \(u,v\le \big\lfloor(\lfloor N/(F-1)\rfloor+1)/F\big\rfloor\), an integer checked to be strictly less than \(F/2\). Consequently \(w=v-u\) must be the unique centered residue of \((N+1)/F\) modulo \(F\). The product \(uv=((N+1)/F-w)/F\) is then forced. Since \(w^2+4uv=(u+v)^2\), this integer would be a square. It is not a square in any of the five exact replays, which proves each is prime.

## Second sharp example

The independent 41-digit chain in cert_41_digits.json is verified using ordinary Pocklington certificates. Each line is either a small prime checked by trial division, or gives a product \(F=\prod q^e\mid N-1\) of previously verified prime powers, with \(F>\sqrt N\) and witnesses satisfying \(a^{N-1}\equiv1\pmod N\) and \(\gcd(a^{(N-1)/q}-1,N)=1\) for each listed \(q\). For every prime divisor \(r\) of \(N\), the same order argument then gives \(F\mid r-1\), hence \(r>\sqrt N\), proving primality. The fifth output again equals twice the fourth.

Run python verify.py to replay both certificates and see the full numbers. The verifier output is saved in verification.log.
