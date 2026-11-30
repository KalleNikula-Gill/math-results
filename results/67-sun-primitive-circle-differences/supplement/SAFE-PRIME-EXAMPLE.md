# A compact 61-digit adjacent-sum example

Take the prime
\[
 p=5740754079779455397596930805901071258647158589789381907834963,
\]
with \(q=(p-1)/2\) also prime. The accompanying exact
Pocklington log and verify_safe_prime_example.py prove both
primality statements without relying on a probable-prime filter.

Instead of writing an astronomically long cycle, start with the
geometric circle \(1,4,4^2,\ldots,4^{q-1}\pmod p\). Its vertices
are all nonzero quadratic residues: \(4\ne1\) has order \(q\).
Every adjacent sum is a nonsquare, since it is \(5\) times a
square, and \(5^q=-1\pmod p\). The only nonprimitive nonsquare
is \(-1\), of order 2. It occurs at exactly one edge, starting at
\[
 a=2296301631911782159038772322360428503458863435915752763133985
       \equiv-5^{-1}\pmod p.
\]
Put \(b=4a\bmod p\). Cut the edges \((a,b)\) and \((1,4)\) and
replace them by \((a,1)\) and \((b,4)\), reversing the
intervening arc if writing a cyclic list. The new adjacent
sums are \(a+1\) and \(4(a+1)\), both nonsquares and neither
equal to \(-1\); the verifier checks these congruences.
This is a complete compressed specification of one cycle.

The repair works for every safe prime \(p=2q+1>19\) with
\(q\) prime, though the multiplier and chosen second edge
can change. Choose \(h\ne1\) in the squares with \(1+h\)
nonsquare. There are exactly \((p+1)/4\) squares \(t\)
with \(1+t\) nonsquare: \(-1\) is not square and
\(\sum_{t\in Q}\eta(1+t)=(-1-1)/2=-1\), by a principal
and a quadratic character sum. The geometric cycle with
ratio \(h\) has only its \(-1\) edge \((a,ha)\) bad.
There are the same \((p+1)/4\) square choices of \(c\)
with \(a+c\) nonsquare; avoid \(a,ha,h^{-1}a,-h^{-1}-a\).
With those exclusions, cut \((a,ha)\) and \((c,hc)\)
and reconnect \((a,c)\) and \((ha,hc)\). Both new sums
are nonsquare and neither is \(-1\).

Replay the specific decimal example:
    python verify_safe_prime_example.py

## A compact directed difference circle at the same prime

The same prime also has a short specification for the difference
clause. Since \((1-4)^q=-1\pmod p\), the directed geometric
circle of ratio \(4\) has exactly one nonprimitive difference,
the edge with tail \(A=3^{-1}\pmod p\). Set
\(C=4^5 A\bmod p\) and \(D=4^{11} A\bmod p\).
These tails occur successively in the geometric circle when
started at \(A\). Remove their outgoing arcs and replace
them with \(A\to4C,\ C\to4D,\ D\to4A\) (heads reduced modulo \(p\)).
The former three directed path segments are thus cyclically
rejoined into one spanning cycle. The exact verifier checks that
the new differences are respectively \(p-1365\), \(p-5592064\),
and \(1398100\), each nonsquare and different from \(-1\).
