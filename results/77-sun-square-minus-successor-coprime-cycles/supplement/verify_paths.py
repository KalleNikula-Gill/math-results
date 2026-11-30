#!/usr/bin/env python3
"""Verify the finite certificates for the square-MINUS-successor problem."""
import json
from math import gcd
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
paths = json.loads((here / "finite_paths.json").read_text())
misses = [int(line.split(":")[0]) for line in Path(sys.argv[1]).read_text().splitlines()]
assert misses == sorted(set(misses))
assert 4 in misses and set(map(int, paths)) == set(misses) - {4}
for key, path in paths.items():
    n = int(key)
    assert path[0] == 0 and path[-1] == n
    assert sorted(path) == list(range(n + 1))
    assert all(gcd(a*a - b, n*n - 1) == 1 for a,b in zip(path,path[1:]+path[:1]))
assert all(gcd(x*x - 4,15)>1 for x in range(1,4))
assert gcd(-1,0) == gcd(1,0) == 1
print(f"{len(paths)} explicit paths verified; n=1 direct.")
print("n=4 impossible: all three interior candidates fail as final predecessor.")
