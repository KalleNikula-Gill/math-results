import sys,collections
for n in map(int,sys.argv[1:]):
 rows=collections.defaultdict(set)
 for l in open(f'math_research/bx{n}.txt'):
  _,lo,hi,*h=map(int,l.split());rows[lo,hi].add(tuple(h))
 with open(f'math_research/bun{n}.txt','w')as f:
  for j,((lo,hi),H)in enumerate(sorted(rows.items(),reverse=True)):
   print(j,lo,hi,len(H),*sum((list(a)for a in sorted(H)),[]),file=f)
 print(n,[(l,h,len(P))for(l,h),P in sorted(rows.items(),reverse=True)])
