#!/usr/bin/env python3
"""Exact replay of example witnesses and of the large forbidden exponent."""
from hashlib import sha256
from math import gcd, isqrt, lcm
from pathlib import Path
import sys


def proof_witness(u, v, m, t, shared_radical, seed_sig):
    """Replay matching signatures using the two seed factorizations."""
    Q = 10**m
    N = Q**t - 1
    B, rem = divmod(N, Q - 1)
    assert rem == 0 and u + v == Q - 1
    assert Q**(t-1) <= u*B < Q**t
    assert v*B == Q**t - 1 - u*B > 0
    assert gcd(shared_radical, B) == 1
    a, b = str(u).zfill(m)*t, str(v).zfill(m)*t
    assert len(a) == len(b) == m*t
    if len(a) < 100_000:
        assert int(a) == u*B and int(b) == v*B
    # For larger t the decimal strings represent the two products
    # directly by the positional expansion B=1+Q+...+Q**(t-1).
    print(f"{m*t:,} digits each: repeat {u} and {v} {t:,} times")
    print(f"  both signatures = {seed_sig} adjoined to the signature of B")
    print(f"  SHA-256 first / second: {sha256(a.encode()).hexdigest()}  {sha256(b.encode()).hexdigest()}")
    return a,b


def repeating_142857(d):
    assert d%6 == 0
    N = 10**d-1
    C,rem = divmod(N,7)
    assert rem == 0 and gcd(C,10) == 1
    u,v = 2*C,5*C
    assert u+v == N and 10**(d-1) <= u <= v < 10**d
    assert 10**6-1 == 7*142857 and (2*142857,5*142857) == (285714,714285)
    a,b = '285714'*(d//6), '714285'*(d//6)
    assert len(a)==len(b)==d
    if d<100_000:
        assert int(a)==u and int(b)==v
    print(f"{d:,} digits each: repeat 285714 and 714285 {d//6:,} times")
    print("  both signatures = (1,) adjoined to the signature of C")
    print(f"  SHA-256 first / second: {sha256(a.encode()).hexdigest()}  {sha256(b.encode()).hexdigest()}")


def small_prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))


def safe_chain():
    chain = [
        2147483647,
        85253262539898169,
        199855231687271397976295385781307,
        2870377039889727698798465402950535629323579294894690953917481,
        5740754079779455397596930805901071258647158589789381907834963,
    ]
    assert small_prime(chain[0])
    print("trial division prime:", chain[0])
    for q,N in zip(chain,chain[1:]):
        # For any prime t|N, the multiplicative order of 2 modulo t
        # divides N-1 but not (N-1)/q. Thus q|t-1, so t>sqrt(N).
        # This is Pocklington's criterion with one large prime divisor.
        assert (N-1)%q == 0 and q*q > N
        assert pow(2,N-1,N) == 1
        assert gcd(pow(2,(N-1)//q,N)-1,N) == 1
        print("Pocklington prime:", N)
    return chain[-2:]


def absent_exponent_checks(ell,P):
    assert ell>5 and ell%4 == 1 and P==2*ell+1
    assert 10%P not in (0,1,P-1)
    assert pow(2,ell,P) == P-1
    order = ell if pow(10,ell,P)==1 else 2*ell
    assert pow(10,order,P) == 1
    print(f"all singleton exponent multiples of {ell} absent; "
          f"10 has order {order} mod {P}")


if __name__ == "__main__":
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    assert all(small_prime(p) for p in (2,5,7,17,29,41,59,83))
    assert 14 == 2*7 and 85 == 5*17
    assert lcm(*(p*(p-1) for p in (2,5,7,17))) == 28560
    assert tuple(pow(10,k,7) for k in range(1,7)) == (3,2,6,4,5,1)
    assert not any((i*i+j*j)%4==3 for i in range(4) for j in range(4))
    assert not any(a*a+b*b==9 for a in range(1,4) for b in range(1,4))
    for d in (121,601,1_000_003):
        assert d%6
        if d < 1000 or "--million" in sys.argv:
            a,b = proof_witness(2,7,1,d,14,(1,))
            if d in (121,601):
                assert (Path(__file__).parent / f'{d}-digit-witness.txt').read_text() == a+'\n'+b+'\n'
    proof_witness(14,85,2,28561,2*5*7*17,(1,1))
    repeating_142857(6)
    if "--million" in sys.argv:
        repeating_142857(1_000_002)

    fifth_powers = sorted({pow(r,5,41) for r in range(41)})
    assert fifth_powers == [0,1,3,9,14,27,32,38,40]
    assert pow(2,5,41) == 32 and pow(2,20,41) == 1
    assert pow(10,5,41) == 1
    residual = [(pow(10,d,41)-33)%41 for d in range(5)]
    assert residual == [9,18,26,24,4]
    assert set(residual) & set(fifth_powers) == {9}
    print("all singleton a ≡ 5 (mod 20) absent; fifth-power residues:", fifth_powers)
    absent_exponent_checks(29,59)
    absent_exponent_checks(41,83)
    absent_exponent_checks(*safe_chain())
