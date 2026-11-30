"""Independent exact construction of the cyclic adjacent-product permutation."""
import sys

def nested_pairs(h,start):
    p={}
    u=(h+1)//2
    for j in range(1,u+1):
        p[2*j-1]=(start+u-j,start+u+j-1)
    center=start+2*u+h//2
    for j in range(1,h//2+1):
        p[2*j]=(center-j,center+j)
    assert len(set(sum((list(v) for v in p.values()),[])))==2*h
    return p

def select(t,L):
    a=set()
    for k in range(L,0,-1):
        if k<=t:
            t-=k
            a.add(k)
    assert t==0
    return a

def construct(n):
    assert n>=160
    r=n//8;s=r-1;A=n-r-1
    large=nested_pairs(r,r+1)
    start=3*r+2
    small=nested_pairs(s,start+2*s)
    big=[(A+i,*large[i],i) for i in range(1,r+1)]
    little=[(start+2*i-1,*small[i],start+2*i-2) for i in range(1,s+1)]
    used=sum((list(b) for b in big+little),[])
    assert n not in used and len(set(used))==len(used) and all(1<=x<n for x in used)
    rest=sorted(set(range(1,n))-set(used))+[n]
    def energy(w):return sum(a*b for a,b in zip(w,w[1:]+w[:1]))
    q,t=divmod((-energy(used+rest))%(n*n),A)
    large_sw,small_sw=select(q,r),select(t,s)
    for S,L in [(large_sw,big),(small_sw,little)]:
        for i in S:
            a,b,c,d=L[i-1]
            L[i-1]=(a,c,b,d)
    w=sum((list(b) for b in big+little),[])+rest
    if w[-2]<w[0]:
        w=w[-2::-1]+[n]
    assert sorted(w)==list(range(1,n+1))
    assert w[-1]==n and w[-2]>w[0] and energy(w)%(n*n)==0
    return w,energy(w)
if __name__=='__main__':
    for arg in sys.argv[1:] or ['160','2026']:
        n=int(arg)
        w,W=construct(n)
        print(n,W,*w)
