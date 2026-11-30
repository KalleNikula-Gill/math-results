#!/usr/bin/env python3
"""No dependency beyond Python's standard library."""
import json
from pathlib import Path
examples=json.loads(Path(__file__).with_name('GENERAL-EXAMPLES.json').read_text())
for e in examples:
    n=e['n'];X=e['X'];multiplicities=e['multiplicities']
    assert 27*X**3<=4*n**4<27*(X+1)**3
    assert all(x>0 and count>0 for x,count in multiplicities)
    assert sum(count for x,count in multiplicities)==n
    assert max(x for x,count in multiplicities)==X
    S=sum(x*count for x,count in multiplicities)
    C=sum(x**3*count for x,count in multiplicities)
    assert S*S==C
    print(f'n={n}, attained largest entry={X}, {len(multiplicities)} distinct values')
