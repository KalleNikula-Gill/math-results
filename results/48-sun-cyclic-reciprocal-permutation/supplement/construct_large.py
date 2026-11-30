"""Independent constructive p>=729 replay. Inputs are denominator labels."""
from math import isqrt
import sys

def build(p):
    assert p>=729 and all(p%d for d in range(2,isqrt(p)+1))
    s=isqrt(4*(p-1)-1)+1
    h=s//2
    assert h*(s-h)>=p-1 and p>13*s+3
    u=[0]+[pow(a,-1,p*p) for a in range(1,p)]
    available=set(range(1,p))-{1,2,p-1,p-2}
    blocks=[]
    choices=[[],[]]
    def take(a,paired):
        available.remove(a)
        if paired:available.remove(p-a)
    def get3(paired):
        z=[]
        for _ in range(3):
            a=min(available)
            take(a,paired)
            z.append(a)
        return z
    def diff(a,b,c,d):
        return (u[a]-u[d])*(u[c]-u[b])
    for i in range(s):
        a,b,c=get3(True)
        for d in sorted(available):
            z=(diff(a,b,c,d)-diff(p-a,p-b,p-c,p-d))%(p*p)
            assert z%p==0
            dz=z//p
            if dz not in choices[1]:
                choices[1].append(dz)
                break
        else:raise AssertionError(p)
        take(d,True)
        A=[a,b,c,d,p-a,p-c,p-b,p-d]
        B=[a,c,b,d,p-a,p-b,p-c,p-d]
        blocks.append([A,B])
    for i in range(s):
        a,b,c=get3(False)
        d=next(d for d in sorted(available) if diff(a,b,c,d)%p not in choices[0])
        choices[0].append(diff(a,b,c,d)%p)
        take(d,False)
        blocks.append([[a,b,c,d],[a,c,b,d]])
    filler=sorted(available|{1,2})+[p-2,p-1]
    def flatten(lifts,modp):
        return sum((block[int((j in lifts) if j<s else ((j-s) in modp))]
                    for j,block in enumerate(blocks)),[])+filler
    def E(f):
        return sum(u[x]*u[y] for x,y in zip(f,f[1:]+f[:1]))%(p*p)
    def chosen(values,need):
        dp=[{0:None}]+[{} for _ in range(h)]
        for j,v in enumerate(values):
            for k in range(min(h,j+1),0,-1):
                for x in dp[k-1]:
                    dp[k].setdefault((x+v)%p,(x,j))
        assert need in dp[h]
        ans=set()
        for k in range(h,0,-1):
            need,j=dp[k][need]
            ans.add(j)
        assert need==0 and len(ans)==h
        return ans
    baseline=E(flatten(set(),set()))
    modp=chosen(choices[0],(-baseline)%p)
    after=E(flatten(set(),modp))
    assert after%p==0
    lifts=chosen(choices[1],(-(after//p))%p)
    out=flatten(lifts,modp)
    assert sorted(out)==list(range(1,p))
    assert out[-2:]==[p-2,p-1]
    assert sum(pow(x*y,-1,p*p) for x,y in zip(out,out[1:]+out[:1]))%(p*p)==0
    return out
for arg in sys.argv[1:] or ['733','2027']:
    p=int(arg)
    out=build(p)
    print(p,*out)
