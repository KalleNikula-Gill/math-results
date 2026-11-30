#!/usr/bin/env python3
"""Offline, standard-library replay for the sharp rotate-and-add examples."""
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def rotadd(n):
    s = str(n)
    h = len(s) // 2
    if not h:
        return n+n
    return n+int(s[-h:]+s[h:len(s)-h]+s[:h])


def rotations(chain):
    assert len(chain)==5
    assert all(rotadd(n)==m for n,m in zip(chain,chain[1:]))
    nxt=rotadd(chain[-1])
    assert nxt>2 and nxt%2==0
    return nxt


def verify_pocklington(path):
    data=json.loads(path.read_text())
    proved=set()
    for N,ws in data['certificate']:
        assert N not in proved and N>=2
        if not ws:
            assert N<=10**7 and all(N%q for q in range(2,isqrt(N)+1))
        else:
            assert len({w[0] for w in ws})==len(ws)
            F=prod(q**e for q,e,_ in ws)
            assert (N-1)%F==0 and F*F>N
            for q,e,a in ws:
                assert q in proved and e>=1
                assert pow(a,N-1,N)==1
                assert gcd(pow(a,(N-1)//q,N)-1,N)==1
        proved.add(N)
    chain=data['chain']
    assert all(N in proved for N in chain)
    nxt=rotations(chain)
    print(f"Pocklington: all {len(chain)} chain members are prime.")
    for N in chain: print(N)
    print(f"Composite fifth output: {nxt} = 2 * {nxt//2}")
    return chain


def mul(x,y,D,N):
    a,b=x
    c,d=y
    return ((a*c+b*d*D)%N,(a*d+b*c)%N)


def ring_pow(x,e,D,N):
    out=(1,0)
    while e:
        if e&1: out=mul(out,x,D,N)
        x=mul(x,x,D,N)
        e>>=1
    return out


def norm_one(N,D,v):
    inv=pow(v*v-D,-1,N)
    return ((v*v+D)*inv%N,2*v*inv%N)


def order_checks(N,D,v):
    if gcd(2*D*(v*v-D),N)!=1:return False
    x=norm_one(N,D,v)
    a,b=x
    assert (a*a-D*b*b)%N==1
    if ring_pow(x,N+1,D,N)!=(1,0):return False
    for q in (2,5):
        A,B=ring_pow(x,(N+1)//q,D,N)
        if gcd(gcd(A-1,B),N)!=1:return False
    return True


def quadratic_exclusion(N,F):
    assert N>2 and F>2 and (N+1)%F==0 and N<(F-1)**3
    upper=(N//(F-1)+1)//F
    assert 2*upper<F
    Z=(N+1)//F
    w=(Z+F//2)%F-F//2
    uv=(Z-w)//F
    disc=w*w+4*uv
    assert disc>=0 and isqrt(disc)**2 !=disc


def verify_structured(path):
    data=json.loads(path.read_text())
    chain=data['chain']
    F=10**data['F_power']
    assert len(chain)==len(data['witnesses'])
    for N,(D,v) in zip(chain,data['witnesses']):
        quadratic_exclusion(N,F)
        assert order_checks(N,D,v)
    nxt=rotations(chain)
    print(f"Norm-one order + quadratic exclusion: all {len(chain)} chain members are prime.")
    print(f"F = 10^{data['F_power']}, witnesses (D,v) = {data['witnesses']}")
    for N in chain: print(N)
    print(f"Composite fifth output: {nxt} = 2 * {nxt//2}")
    return chain


if __name__=='__main__':
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    verify_pocklington(HERE/'cert_41_digits.json')
    for path in sorted(HERE.glob('struct_*.json')):
        verify_structured(path)
