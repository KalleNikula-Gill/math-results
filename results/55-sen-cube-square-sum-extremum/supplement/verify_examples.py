#!/usr/bin/env python3
"""Exact arithmetic examples of the proven extremum at special lengths."""
for b in (2,3,10,10**5,10**20,10**60):
    n=2*b**3-3*b+1
    assert (4*b*(b*b-1))%3==0
    a=4*b*(b*b-1)//3
    T=b*a
    S=T+(n-1)*a
    assert S*S==T**3+(n-1)*a**3
    assert 2*S==3*a*a and 3*T*T>2*n*n
    print(f'b={b}\nn={n}\nA(n)={T}\nother entry={a}\n')
