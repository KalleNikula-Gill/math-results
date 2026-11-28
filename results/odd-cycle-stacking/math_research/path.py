def msg(x):
 if x<=1:return 2*x-3
 if x%2:return (x-3)//2
 return x//2
def prog(a):
 out=[0];s=0;active=False
 for v in a:
  active|=bool(v)
  s=msg(s+v) if active else 0
  out.append(s)
 return out
def pathtest(a):
 n=len(a)
 for cut in range(n):
  b=a[cut:]+a[:cut]
  f=prog(b);h=prog(b[::-1])[::-1]
  for i,x in enumerate(b):
   if f[i]+x+h[i+1]>0:return (i+cut)%n,cut
 return None
if __name__=='__main__':
 for n in range(3,16):
  a=[0]*(2*n+1);a[n-1]=a[n+1]=1
  for k in [5*2**(n-1)-6,5*2**(n-1)-5,5*2**(n-1)-4,5*2**(n-1)-3]:
   a[0]=k; print(n,k,pathtest(a),end='; ')
  print()
