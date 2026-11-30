#!/usr/bin/env python3
"""Replay explicit certificates and exhaustive exception calculations."""
import json
from functools import lru_cache
from math import gcd
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
claims = json.loads((here / "finite_paths.json").read_text())
unsupported = []
for line in Path(sys.argv[1]).read_text().splitlines():
    unsupported.append(int(line.split(":")[0]))
assert unsupported == sorted(set(unsupported))
exceptions = {2, 5, 11}
assert set(map(int, claims)) == set(unsupported) - exceptions
assert set(unsupported) & exceptions == exceptions
for n_s, path in claims.items():
    n = int(n_s)
    assert path[0] == 0 and path[-1] == n
    assert sorted(path) == list(range(n + 1))
    assert all(gcd(a*a + b, n*n - 1) == 1 for a,b in zip(path,path[1:]+path[:1]))
for n in sorted(exceptions):
    @lru_cache(None)
    def count(last, remaining):
        if not remaining:
            return int(gcd(last*last+n, n*n-1)==1)
        return sum(count(v, remaining ^ (1 << v)) for v in range(1,n)
                   if remaining >> v & 1 and gcd(last*last+v,n*n-1)==1)
    allowed = count(0,(1 << n)-2)
    assert allowed == 0
    print(f"n={n}: {allowed} Hamilton paths ({count.cache_info().currsize} distinct states)")
assert gcd(1,0) == 1
print(f"{len(claims)} explicit paths verified; n=1 direct; exactly the three exceptions fail.")
