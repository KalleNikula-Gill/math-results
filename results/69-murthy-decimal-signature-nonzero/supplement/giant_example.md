# A compressed 4096-digit witness

Let

    k = 414021080263904758438973392224043625763156369601359179892314706550664381860544688559243314296433469321540665933669483980884158841064019022120477321857295021716519655826751
    s = 567
    q = k*2^s + 1
    N = q^12

No long expansion of N is needed. The integer k is positive
and odd and is less than 2^s. Exact modular exponentiation
gives
\[
 7^{(q-1)/2} \equiv -1\pmod q .
\]
For each prime divisor r of q, the multiplicative order of
7 modulo r therefore contains the full factor 2^s of q−1,
so r ≥ 2^s+1 > √q. Thus q is prime by Proth's criterion.

The exact inequalities
\[
4096\cdot10^{4092} \le q^{12}
 <4097\cdot10^{4092}
\]
give the length and prefix. The signature is the singleton
multiset [12], the same as that of 4096=2^12.

Replay all of this with [verify_giant.py](verify_giant.py) and
the parameters in [giant_example.json](giant_example.json).
