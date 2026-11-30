# Alternate family with a two-choice actual value

**Problem.** Let \(t(n)\) be the largest nonnegative integer \(t\) such that
\((t!)^2\mid n!\). Write \(p\) for the least prime \(\ge n/2\).
Murthy’s eventual formula, stated for
[OEIS A096123](https://oeis.org/A096123) and related to
[A096974](https://oeis.org/A096974), predicts \(t(n)=p-1\) for all
sufficiently large \(n\). Equivalently, the factorial quotient \(n!/t(n)!\)
would eventually equal \(n!/(p-1)!\). Our \(n\) are even with nonprime
\(n/2\), so the proof works under either convention \(\ge n/2\) or \(>n/2\).

**Disproof.** For every even \(H\ge4\), put \(M=2^H\) and \(n=2M-4\).
Then
\[
   M-2\ \leq\ t(n)\ \leq\ M-1\ <\ p-1.
\]
In fact the error \((p-1)-t(n)\) is unbounded.

## Infinite family

The lower bound follows from \(n=2(M-2)\) and the integrality of
\(\binom{2(M-2)}{M-2}\).

For the upper bound, Legendre’s formula gives \(v_2(N!)=N-s_2(N)\),
where \(s_2(N)\) is the sum of the binary digits of \(N\). For example, this
identity follows by writing \(N\) as a sum of powers of two and summing
\(\sum_{i\ge1}\lfloor N/2^i\rfloor\). The binary expansion of
\(n=2^{H+1}-4\) has ones at positions \(2,\ldots,H\), so
\[
v_2(n!)=2M-H-3,\qquad 2v_2(M!)=2M-2.
\]
The necessary valuation is short by \(H+1\), so \((M!)^2\) does not divide
\(n!\). Monotonicity of the factorial divisibility requirement implies
\(t(n)\le M-1\).

The three integers \(M-2,M-1,M\) are all composite: the outside two
are even and exceed two, and
\[
  M-1=(2^{H/2}-1)(2^{H/2}+1).
\]
As \(n/2=M-2\), this proves \(p\ge M+1\), hence \(p-1\ge M\) as claimed.
The family grows without bound, refuting the eventual formulation.

## Unbounded error, with an explicit family of larger gaps

Fix any integer \(B\ge1\) and take \(H=2+(B+4)!\), which is even.
For each \(j=-2,-1,0,\ldots,B\), fix a prime divisor \(q\) of \(4+j\).
If \(q=2\), then \(j\) is even and \(q\mid 2^H+j\).
Otherwise \(q-1\mid H-2\), so Fermat’s little theorem gives
\(2^H+j\equiv4+j\equiv0\pmod q\).
In either case \(2^H+j\ge 2^H-2>B+4\ge q\), so this is a proper
divisor. Thus every integer in the interval \([M-2,M+B]\) is composite.
The prediction is at least \(M+B\) while the actual value is at most
\(M-1\); it overestimates \(t(n)\) by at least \(B+1\).

## Sharp actual values and a large exact example

For any \(H\) in the infinite family, put \(T=M-1\). Then \(t(n)=T\)
if and only if every prime \(q\mid T\), with \(T=q^a u\), satisfies
\[
   v_q\left(\binom{2u}{u}\right)\ \ge a.
\]
Indeed, for \(q\nmid T\) and \(d=q^i\), the remainder \(r=T\bmod d\)
is at least one, so the difference
\[
   \left\lfloor(2T-2)/d\right\rfloor
         -2\left\lfloor T/d\right\rfloor
     =\left\lfloor(2r-2)/d\right\rfloor
\]
is nonnegative. For \(q\mid T\), \(q\) is odd, and passing from
\((2T)!\) to \((2T-2)!\) removes valuation exactly \(a\) at \(q\).
Legendre’s formula shows
\(v_q(\binom{2T}{T})=v_q(\binom{2u}{u})\): the terms through \(q^a\)
cancel, and the remaining terms are precisely those of the smaller
binomial. These prove the test.

Both values in the two-choice enclosure occur. For instance, at \(H=22\),
\(T=4194303=3\cdot23\cdot89\cdot683\); the excesses
\(v_q((2T-2)!)-2v_q(T!)\) at those primes are respectively
\(9,3,1,0\). The upper value \(t(8388604)=4194303\) therefore holds.

For an exact large example of the lower value, take \(H=2558\):
\[
\boxed{n=2^{2559}-4,\qquad t(n)=2^{2558}-2.}
\]
The number \(n\) has 771 decimal digits. To certify exactness, set
\(q=2^{1279}-1\), which is prime by the integer certificate below.
Then \(T=q(q+2)\) and
\[
   v_q((2T-2)!)=2q+5,\qquad 2v_q(T!)=2q+6.
\]
For example, the floors of \(2T-2\) divided by \(q,q^2\) are
\(2q+3,2\); those of \(T\) are \(q+2,1\), and no higher power
contributes. Thus \(t(n)\ne T\) and the only other possibility is \(M-2\).

The pure Python replay **verify.py** verifies the primality assertion with
the Lucas–Lehmer recurrence \(s_0=4\), \(s_{i+1}\equiv s_i^2-2\pmod q\).
The residue \(s_{1277}\) equals zero. To see why this is a certificate,
in general let \(q=2^h-1\) with \(h\ge3\) odd and suppose the analogous
residue \(s_{h-2}\) vanishes. For any prime divisor \(r\) of \(q\), we have
\(r\ne2,3\). In \(\mathbf F_{r^2}\), let \(\alpha=2+\sqrt3\), whose
inverse is \(2-\sqrt3\). By induction,
\(s_i=\alpha^{2^i}+\alpha^{-2^i}\) in this field.
Then \(s_{h-2}=0\) forces \(\alpha^{2^{h-1}}=-1\), so \(\alpha\) has order
\(2^h\). Frobenius sends \(\sqrt3\) either to itself or to its negative,
so \(\alpha^r\) is \(\alpha\) or \(\alpha^{-1}\). Thus \(2^h\) divides
\(r-1\) or \(r+1\), implying \(r\ge2^h-1=q\). This proves primality.

Run **python3 verify.py** for the complete 771-digit example and the
302-digit \(H=1002\) example; neither requires forming a factorial.

The same code run as **python3 verify.py 19937** also gives the exact
12,004-digit counterexample
\[
\boxed{n=2^{39875}-4,\qquad t(n)=2^{39874}-2.}
\]
It uses the identical certificate argument with \(q=2^{19937}-1\), and
the verified decimal SHA-256 of \(n\) (no newline) is
**d3d41c0479c4fbf7b06892bc44f99f911a984145a6117615ca49755ff4ac6e2d**.
