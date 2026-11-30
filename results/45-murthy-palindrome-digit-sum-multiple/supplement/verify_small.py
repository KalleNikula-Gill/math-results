"""Independently check the complete finite n<90 certificate; no search/dependencies."""
from pathlib import Path
records=Path(__file__).with_name("small_witnesses.txt").read_text().splitlines()
assert len(records)==89
for n,line in enumerate(records,1):
    label,s=line.split()
    assert int(label)==n
    assert len(s)==n and s[0]!="0"
    assert all(c in "0123456789" for c in s)
    assert int(s)%n==0
    digit_sum=sum(map(int,s))
    assert digit_sum>0 and digit_sum%n==0
    w=s.rstrip("0") if n%10==0 else s
    assert w and w==w[::-1]
print("Verified all 89 decimal witnesses, n=1 through 89.")
