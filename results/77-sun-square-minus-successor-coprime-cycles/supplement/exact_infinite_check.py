from math import isqrt,prod
import sys

def primes(n):
    s=bytearray(b'\x01')*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]

def check(N):
    P=primes(8000)
    stats=[0,0]; failures=[]
    B=2
    for p in P[1:]:
        if p>=2000:break
        B*=p
        for j,s in enumerate(P):
            if s<=p:continue
            if s>=2000:break
            if 8*B*s*s<=N:continue
            M=64*B*s**4
            q0=max((N+1)//B,8*p if p>3 else 0)
            # Cheap sufficient bound if every selected prime is pessimistically replaced by s.
            t=0;U=M
            while U>=s:U//=s;t+=1
            if 3*(q0+1)*t+(3*t+7)*s<=q0*s:stats[0]+=1;continue
            T=1;num=0
            for i in range(j,len(P)):
                T*=P[i]
                if T>=M:break
                num=num*P[i]+T//P[i] # num / T = reciprocal sum
                k=i-j+1
                q=max(q0,isqrt(T//B))
                if q*T < 3*(q+1)*num+(3*k+7)*T:
                    failures.append((p,s,k,q,num,T))
                stats[1]+=1
            else:raise AssertionError('sieve was too short')
    return stats,failures

if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 10_000_000
    stats,fail=check(N)
    print(N,stats,len(fail),fail[:100])
    if fail: raise SystemExit(1)
