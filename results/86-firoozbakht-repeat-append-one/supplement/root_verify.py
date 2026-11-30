from math import gcd
c,f=641,19841
J=c*f
assert J==12718081 and c%20==f%20==1
assert pow(10,32,c)==1 and pow(10,32,f)==f-1
assert 500000==32*15625
x=10**500000
assert (x-1)%c==(x+1)%f==0
A=(x-1)//c
B=(x+1)//f
u,v=(A-B)//2,(A+B)//2
assert A%2==B%2==1 and 0<u<v<x-1 and v%10==0 and gcd(u,v)==1
D=A*B
assert D>x-1 and D*J==x*x-1
assert (10241*x-9600)==J*v
n=J*v*v//10
assert x*x//10<n<x*x
assert n*(10*J)==(10241*x-9600)**2
assert pow(10,3,91)==90
for r in (1,2):
    X=10**(3*r+1)
    a,b=(7,13) if r%2==0 else (13,7)
    assert (X-3)%a==(X+3)%b==0
    assert ((X-3)//a)*((X+3)//b)==100*((10**6)**r-1)//91+1
print("Verified the primitive million-digit block and elementary small-family replays.")
