#!/usr/bin/env python3
from math import gcd,isqrt

def step(a,b,c):
    return b,c,abs(c-b-a)

def classify(a,b,c):
    g=gcd(a,b,c)
    a,b,c=[p//g for p in (a,b,c)]
    H=max(a,b,c);idx=3
    target=(c-a)&1
    while True:
        if c==a:
            assert target==0
            return ('bounded',g,idx,(a,b),H)
        if c<a:
            a,b,c=step(a,b,c)
            idx+=1;H=max(H,c)
        D=c-a
        assert D>0
        t,r=divmod(b,D)
        A=a+t*D
        a,b,c=(r,A+D,D-r)
        idx+=2*t+1
        H=max(H,A+D)
        if r==0 and b%D==0:
            assert D==1 and target==1
            m=b;w=m*m-(idx-1);start=max(H,m)**2-w
            return ('unbounded',g,start,w,m)

def direct(x,y,z,limit):
    vals=[x,y,z];running=max(vals)
    if limit>=3:yield 3,running,tuple(vals)
    for i in range(4,limit+1):
        vals=list(step(*vals));running=max(running,vals[-1])
        yield i,running,tuple(vals)

for x in range(1,15):
 for y in range(1,15):
    for z in range(1,15):
        tag,g,j,d,H=classify(x,y,z)
        for t,r,state in direct(x,y,z,200):
            if t<j:continue
            if tag=='bounded':
                assert r==g*H and state[0]==state[2]
            else:
                assert r==g*isqrt(t+d)
print('Direct vs accelerated classification verified on 2744 positive seeds through index 200')
for xyz,w in [((1,2,2),9),((1,2,4),29),((1,2,8),157)]:
    tag,g,j,w0,m=classify(*xyz)
    assert tag=='unbounded' and w0==w
    print(xyz,'offset',w0,'valid from index',j)
C0=10**999999
assert 10**999999 <= C0 <= 2*C0 < 10**1000000
for C in (2,C0):
    tag,g,j,w,m=classify(C,2*C,2*C)
    assert (tag,g,j,w)==('unbounded',C,7,9)
for A,B in ((2,7),(2**1000,10**2000)):
    tag,g,j,w,m=classify(A,B,A+1)
    assert (tag,g,j,w,m)==('unbounded',1,2*B+3,(A+B+1)**2-2*B-3,A+B+1)
print('Scaled million-digit seed and giant primitive offset independently replayed')
