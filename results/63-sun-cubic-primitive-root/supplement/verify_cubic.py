from collections import defaultdict
from math import isqrt

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def eligible(p):
    Q=defaultdict(list)
    y=1
    while 2*y**3<p:
        if prime(y+1):
            x=0
            while (q:=x**3+2*y**3)<p:
                if prime(q):Q[y].append((x,q))
                x+=1
        y+=1
    return dict(Q)

def verify(p,Y,V):
    assert prime(p) and p>5
    Q=eligible(p)
    assert {y:tuple(q for x,q in a) for y,a in Q.items()}==Y
    X={q for a in Q.values() for x,q in a}
    assert {q for L in V.values() for q in L}==X
    assert all(0<e<p-1 and (p-1)%e==0 and pow(q,e,p)==1 for e,L in V.items() for q in L)
    orders={q:next(k for k in range(1,p) if pow(q,k,p)==1) for q in sorted(X)}
    assert set(orders)==X and max(orders.values())<p-1
    print("A344173 EXACT",p,"candidate enumeration by y",Q)
    print("Eligible primes and exact orders:",list(orders.items()))
    print("Quadratic nonresidues:",[q for q in sorted(X) if pow(q,(p-1)//2,p)==p-1])
    return orders

a=verify(71,{1:(2,3,29),2:(17,43)}, {35:(2,3,29,43),10:(17,)})
assert a=={2:35,3:35,17:10,29:35,43:35}
assert tuple(q for q in a if pow(q,35,71)==70)==(17,)
b=verify(5101,{
    1:(2,3,29,127),2:(17,43,359,2213,3391),4:(857,1459),6:(433,557),
    10:(2027,2729,3331),12:(3457,3581,4787)
}, {
    2550:(3,17,127,359,433,557,857,1459,2027,2729,3457,3581,4787),
    1700:(2,29,2213,3331),
    300:(43,3391)
})
assert b=={2:1700,3:1275,17:75,29:1700,43:300,127:255,359:255,433:1275,557:30,
           857:50,1459:255,2027:1275,2213:1700,2729:425,3331:1700,3391:300,
           3457:510,3581:17,4787:2550}
