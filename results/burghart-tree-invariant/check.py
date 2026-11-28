from functools import cache
import sympy as sp

x,y,z=sp.symbols("x y z")
def R(*branches):
    return tuple(sorted(branches))
@cache
def size(T): return 1+sum(map(size,T))
@cache
def a(T):
    return sp.expand(y+x*sp.prod(a(C) for C in T)) if T else y
@cache
def m(T):
    p=sp.cancel((1-a(T).subs({x:z,y:1-z}, simultaneous=True))/z)
    return sp.expand(p+x*sum(m(C)*sp.prod(a(D) for j,D in enumerate(T) if i!=j) for i,C in enumerate(T)))
L=R(); U=R(L); V=R(L,L)
X=R(L,R(V)); Y=R(R(L,U))
P=R(X,U); Q=R(Y,V)
assert size(P)==size(Q)==9
assert P!=Q and a(P)==a(Q)
assert a(P)==sp.expand(y+x*y*y*(1+x)*(1+x*y)*(1+x*x*y))
assert m(P)!=m(Q)
S0,S1,S2=R(P,P),R(P,Q),R(Q,Q)
assert len({S0,S1,S2})==3
assert sp.expand(m(S0)+m(S2)-2*m(S1))==0
T,Tp=R(S0,S2),R(S1,S1)
assert size(T)==size(Tp)==39 and T!=Tp and a(T)==a(Tp)
assert m(T)==m(Tp)
print('exact:',size(T), len(sp.Poly(m(T),x,y,z).terms()), 'monomials; equal A and M, distinct rooted trees')
