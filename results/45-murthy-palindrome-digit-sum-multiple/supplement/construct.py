"""Construct the palindrome witnesses prescribed by the proof, using exact modular DP."""
from pathlib import Path
import sys

def verify(n,s):
    assert len(s)==n and s[0]!='0'
    w=s.rstrip('0') if n%10==0 else s
    assert w==w[::-1]
    assert sum(map(int,s))%n==0
    r=0
    for c in s:
        r=(10*r+int(c))%n
    assert r==0

def construct(n):
    if n<90:
        return Path(__file__).with_name('small_witnesses.txt').read_text().splitlines()[n-1].split()[1]
    def val(p):
        a,x=0,n
        while x%p==0:
            x//=p
            a+=1
        return a
    a,b=val(2),val(5)
    m=n//(2**a*5**b)
    t=max(a,b)
    T=t if a and b else 0
    L=n-T
    h=L//2
    R=3*t+3
    if L%2==0 and (R-h)%2:R+=1
    fixed=list(map(int,reversed(str(2**a*5**b).zfill(t)))) if t and not T else [4]
    reserved=fixed.copy()
    desired=4*R+2*T
    while len(reserved)<R:
        remain=R-len(reserved)-1
        reserved.append(max(0,desired-sum(reserved)-9*remain))
    assert all(0<=c<=9 for c in reserved) and sum(reserved)==desired
    mirror=reserved+[4]*(h-R)
    slots=list(range(R,h-1,2))
    for i in slots:
        mirror[i:i+2]=[0,8]
    def weight(i):
        return (pow(10,i,m)+pow(10,L-1-i,m))%m
    baseline=sum(c*weight(i) for i,c in enumerate(mirror))
    if L%2:baseline+=4*pow(10,h,m)
    need=(-baseline)%m
    parent={0:None}
    for i in slots:
        if need in parent:break
        X=(weight(i)-weight(i+1))%m
        prev=list(parent)
        for y in prev:
            for k in range(1,9):
                z=(y+k*X)%m
                parent.setdefault(z,(y,i,k))
    assert need in parent, n
    while need:
        need,i,k=parent[need]
        mirror[i:i+2]=[k,8-k]
    s=''.join(map(str,mirror))
    return s+('4' if L%2 else '')+s[::-1]+'0'*T
if __name__=='__main__':
    for arg in sys.argv[1:] or ['90','1200','2026']:
        n=int(arg)
        s=construct(n)
        verify(n,s)
        print(n,sum(map(int,s)),s)
