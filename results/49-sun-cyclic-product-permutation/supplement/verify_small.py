"""Independent exact check of the explicit certificates for 6 <= n < 160."""
from pathlib import Path
rows=Path(__file__).with_name('small_witnesses.txt').read_text().splitlines()
assert len(rows)==154
for n,row in enumerate(rows,6):
    label,*f=map(int,row.split())
    assert label==n
    assert sorted(f)==list(range(1,n+1))
    assert f[-1]==n and f[-2]>f[0]
    total=sum(a*b for a,b in zip(f,f[1:]+f[:1]))
    assert total%(n*n)==0,(n,total)
print('Certified every n=6 through 159 by explicit permutation.')
