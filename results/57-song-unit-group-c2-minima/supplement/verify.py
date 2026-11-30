"""Small exact verification for the A302109 nesting disproof."""
from math import isqrt,prod
from collections import Counter

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def F(p):
    f=[2] if p%4==1 else []
    z=(p-1)//2
    while z%2==0:z//=2
    for q in range(3,isqrt(z)+1,2):
        if q*q>z:break
        if z%q==0:
            f.append(q)
            while z%q==0:z//=q
    if z>1:f.append(z)
    return tuple(f)

def C2(P):
    Q=Counter(q for p in P for q in F(p))
    return len(P)+2-max(Q.values(),default=0)

P=[p for p in range(3,180,2) if prime(p)]
# Cap one: replacements are 5, 7 or 11 based on single-feature domination.
D=[]
for p in P:
    if any(q<p and len(F(q))==1 and F(q)[0] in F(p) for q in (5,7,11)):
        continue
    D.append(p)
assert D==[3,5,7,11,23,47,59,83,107,167,179]
S=D[:10];A=8*prod(S)
assert C2(S)==11 and A==874033378060920

# Cap two or three: ignore features other than 2 and 3, which gives
# rigorous lower bounds. Class order: neither, only 2, only 3, both.
L=[[p for p in P if (int(2 in F(p)),int(3 in F(p)))==a] for a in ((0,0),(1,0),(0,1),(1,1))]
assert L[0][:10]==[3,11,23,47,59,71,83,107,131,167]
assert [v[:3] for v in L[1:]]==[[5,17,29],[7,19,31],[13,37,61]]
# The maximum prefix needed in any class is k common minus zero quota.
# If a neutral prefix would reach beyond our list, use only its first
# len(L[0]) terms: that underestimates its product and hence remains a
# valid lower bound. The minima below always use short prefixes.
def relaxed(k,t):
    z=None
    for c in range(t+1):
        for a in range(t-c+1):
            for b in range(t-c+1):
                g=k-a-b-c
                if g<0:continue
                M=8*prod(L[0][:g]+L[1][:a]+L[2][:b]+L[3][:c])
                if z is None or M<z[0]:z=(M,g,a,b,c)
    return z

assert relaxed(11,2)==(1121730788464440,7,2,2,0)
assert relaxed(12,2)==(120025194365695080,8,2,2,0)
assert relaxed(13,3)==(1008435978829531560,7,3,3,0)
T=sorted(L[0][:8]+L[1][:2]+L[2][:2]);B=8*prod(T)
assert C2(T)==12 and B==120025194365695080
assert A<relaxed(11,2)[0] and A<8*prod(P[:12])
assert B<8*prod(D) and B<relaxed(13,3)[0] and B<8*prod(P[:14])
assert 167 in S and 167 not in T and B%167!=0
print("a(11) =",A,"prime factors of a(11)/8 =",tuple(S))
print("a(12) =",B,"prime factors of a(12)/8 =",tuple(T))
print("a(12) mod 167 =",B%167)
print("EXACT VERIFIED: nesting is false")
