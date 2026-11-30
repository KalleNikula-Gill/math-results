from math import gcd,isqrt,prod
def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def signature(v):
    out=[]
    for d in range(2,isqrt(v)+1):
        if d*d>v:break
        e=0
        while v%d==0:v//=d;e+=1
        if e:out.append(e)
    if v>1:out.append(1)
    return tuple(sorted(out))
def nextterm(x):
    y=x+1
    a=signature(x)
    while gcd(x,y)!=1 or signature(y)==a:y+=1
    return y
assert nextterm(1)==2 and nextterm(2)==9
x=14986230
A=[2,3,5,7,71363]
B=[13,17,19,43,83]
C=[541,27701]
assert all(prime(p) for p in [x-1]+A+B+C)
assert prod(A)==x and prod(B)==x+1 and prod(C)==x+11
assert len(set(A))==len(set(B))==5 and len(set(C))==2
assert nextterm(x-1)==x and nextterm(x)==x+11
print(x-1,x,x+11,"consecutive orbit terms by the prime-reachability lemma; gap",11)
