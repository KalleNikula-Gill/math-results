"""Offline certificate for two deficient vertices, order 17, and the girth-five extension.
Run with Python 3.10+ without options or third-party packages. All bounds are integer
calculations. The global pair-count test uses exact rational arithmetic. Use --check-smt
with libz3, or --emit-smt 0 through 3 to print the four standard SMT-LIB instances.
"""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

def canonical(rows):
    groups = {}
    for v, row in enumerate(rows):
        indegree = sum((a >> v) & 1 for a in rows)
        groups.setdefault((row.bit_count(), indegree), []).append(v)
    groups = [list(permutations(groups[d])) for d in sorted(groups)]
    best = None
    for blocks in product(*groups):
        p = sum(blocks, ())
        code = 0
        for j, v in enumerate(p):
            for u in p[:j]:
                digit = 2 * ((rows[u] >> v) & 1) + ((rows[v] >> u) & 1)
                code = 3 * code + digit
        if best is None or code < best:
            best = code
    return best

def tournaments(order):
    reps = [()]
    for n in range(order):
        new = {}
        for rows in reps:
            for S in range(1 << n):
                a = tuple(row | ((1 - ((S >> i) & 1)) << n)
                          for i, row in enumerate(rows)) + (S,)
                new.setdefault(canonical(a), a)
        reps = list(new.values())
    return reps

def triangle_data(rows):
    return [sum(1 << v for v in triple) for triple in combinations(range(len(rows)), 3)
            if all((rows[v] & sum(1 << x for x in triple)).bit_count() == 1 for v in triple)]


# For orders other than 17 the entries give (threshold, denominator, constant, b, d, e).
# The local upper bound is (constant+b*m+d*(c+h)+e*(2*z+3*h))/denominator.
PLANES = {
    15: (140, 1, 748, 0, 0, 0),
    16: (112, 4, 3200, -1212, 150, 375),
    18: (121, 903, 974092, -109375, -7575, 36554),
    19: (137, 896, 1316532, -175777, -14229, 37933),
    20: (152, 945, 1771728, -248325, -18447, 41174),
    21: (161, 245, 645932, -75439, 2741, 4312),
    22: (166, 392, 1108506, -116627, 9913, 2793),
}


def local_planes(rows, n=17):
    q = n-8
    missing = n*(n-15)//2
    triangles = triangle_data(rows)
    inside = sum(not (a & b) for a, b in combinations(triangles, 2))
    imbalance = [0] * 7
    edges = []
    for i, row in enumerate(rows):
        for j in range(7):
            if row >> j & 1:
                w = sum(not (mask & ((1 << i) | (1 << j))) for mask in triangles)
                edges.append((i, j, w))
                imbalance[i] += w
                imbalance[j] -= w
    by_size = [0] * 8
    for mask in range(128):
        weight = sum(w for i, j, w in edges if ((mask >> i) ^ (mask >> j)) & 1)
        s = mask.bit_count()
        by_size[s] = max(by_size[s], weight)

    cut = [[0]]
    for r in range(1, q+1):
        prev = cut[-1]
        cut.append([max(prev[u-s] + by_size[s]
                        for s in range(max(0, u-len(prev)+1), min(7, u)+1))
                    for u in range(7*r+1)])
    loss = sorted((-imbalance[i] for i, j, w in edges), reverse=True)
    loss_prefix = [sum(loss[:h]) for h in range(22)]
    base = 6*inside + sum(rows[i].bit_count()*imbalance[i] for i in range(7))
    maxima = [-10**8] * 2
    for m in range(q-2):
        z = m*(m-1)//2
        for h in range(min(21,missing-m)+1):
            total = 7*(q-7)+21-h
            lower = max(0, z-(n-16)*m, total-7*(q-m))
            for c in range(lower, min(7*m, total)+1):
                t = 28+h-7*m+c
                if not 0 <= t <= 7*(q-m):
                    continue
                twice_weight = base + loss_prefix[h] + cut[m][c] + cut[q-m][total-c]
                L = twice_weight + 3*(t-18)**2
                if n != 17:
                    _, den, a, b, d, e = PLANES[n]
                    score = den*L - b*m - d*(c+h) - e*(2*z+3*h)
                    maxima[0] = max(maxima[0], score)
                    continue
                first = 48*L + 12450*m - 1422*(c+h) - 4393*(2*z+3*h)
                second = 23*L + 2092*m - 128*(c+h) - 906*(2*z+3*h)
                maxima[0] = max(maxima[0], first)
                maxima[1] = max(maxima[1], second)
    return maxima

def check_example():
    # Row i uses bit j for i -> j.
    rows = [27794,45364,11321,72211,55968,29065,191,30734,733,1255,506,95266,90885,115992,100106,67372,1843]
    n = len(rows)
    for i, row in enumerate(rows):
        assert not (row >> i & 1) and row.bit_count() == 7
        for j in range(n):
            if row >> j & 1:
                assert not (rows[j] >> i & 1)
                assert any((r >> i & 1) and (r >> j & 1) for r in rows)
    triples = triangle_data(rows)
    assert all(any(r & t == t for r in rows) for t in triples)
    assert 7 in triples and 56 in triples
    assert [((r & ~63).bit_count()) for r in rows[6:]] == [1,4,3,3,3,5,5,5,5,4,3]
    def acyclic(vertices):
        rest = sum(1 << i for i in vertices)
        while rest:
            sinks = [i for i in range(n) if rest >> i & 1 and rows[i] & rest == 0]
            if not sinks:
                return False
            for i in sinks:
                rest ^= 1 << i
        return True
    # Every cycle of the residual graph meets {8,9,10}. Avoiding vertex 7
    # leaves this terminal triangle as its sole possible cycle.
    assert acyclic(i for i in range(6,17) if i not in (8,9,10))
    assert all(rows[i] & ~((1<<11)-1) == 0 for i in (8,9,10))
    assert acyclic(i for i in range(6,17) if i not in (6,7,8,9,10))
    assert rows[6] & ~63 == 1 << 7
    # More directly, enumerate every subset of the eleven remaining vertices.
    # Two disjoint cycles are equivalent to a bipartition with both sides cyclic.
    rest = ((1 << 17) - 1) ^ 63
    def vertices(mask):
        return (i for i in range(n) if mask >> i & 1)
    for small in range(1 << 11):
        half = small << 6
        assert acyclic(vertices(half)) or acyclic(vertices(rest ^ half))
    quartet = [(3,4,5),(2,6,10),(1,7,8),(0,9,14)]
    assert len(set(sum((list(t) for t in quartet), []))) == 12
    assert all(sum(1 << i for i in t) in triples for t in quartet)
    pairs = [(a,b) for a,b in combinations(triples,2) if not a & b]
    def score(pair):
        q = pair[0] | pair[1]
        hits = [(r & q).bit_count() for i,r in enumerate(rows) if not q >> i & 1]
        return hits.count(5) + 3*hits.count(6)
    safe = sum(score(p) <= 2 for p in pairs)
    assert (len(triples), len(pairs), safe) == (120,3613,3506)
    print("Example verified: 120 triangles,", len(pairs), "disjoint pairs,", safe, "low-loss pairs.")

def rank_charge(m, g, floors=(), pure_sources=False, prefix=11):
    # State b bounds the number of previous rows on a single chordless cycle.
    # floors can be imposed on consecutive leading vertices if their order is known.
    states = {0: 0}
    for i in range(1, prefix+1):
        new = {}
        for b,cost in states.items():
            for q in range(i):
                if pure_sources and i == 2 and q != 1:
                    continue
                alpha = max(1, m-i+1+q, g-b)
                if i <= len(floors):
                    alpha = max(alpha, floors[i-1])
                if pure_sources and i >= 3 and q == 0:
                    alpha = max(alpha, 2)
                next_b = b + int(q >= b-1)
                new[next_b] = min(new.get(next_b, 1000), cost+alpha-1)
        states = new
    return min(states.values())


def family_possible(n, r):
    # t counts indegrees <=7, s counts indegrees exactly r.
    for t in range((n+7-r)//(8-r), 6*r+2):
        for s in range(max(1,n-(7-r)*t),t+1):
            for d in range(1,min(s,7)+1):
                if (s-1 <= r*(d-1)
                        and 2*(d-r)*(s-d) <= (d-2)*d*(6*r+1-t)):
                    return True
    return False


@lru_cache(maxsize=None)
def general_charge(m, g, tags):
    states = {(0,0): 0}
    for i in range(1,12):
        following = {}
        for (b,used),cost in states.items():
            for q in range(i):
                alpha = max(1, m-i+1+q, g-b)
                next_b = b + int(q >= b-1)
                for tag in range(-1,len(tags)):
                    if tag >= 0 and used >> tag & 1:
                        continue
                    value = alpha if tag < 0 else max(alpha,tags[tag])
                    new_used = used if tag < 0 else used | (1 << tag)
                    key = next_b,new_used
                    following[key] = min(following.get(key,1000),cost+value-1)
        states = following
    return min(cost+sum(v-1 for j,v in enumerate(tags) if not used >> j & 1)
               for (b,used),cost in states.items())


def order_cap(n, m, g):
    def bound(a,b,tags):
        assert n-(a+b+3) >= 11
        return 7*(a+b+3) - general_charge(m,g,tags)
    def average(u):
        return 7+(7-m)*u//(n-u)
    u = 6*m+1
    b = average(u)
    caps = [bound(m,b,(m,b))]
    if 3*n > (16-m-g)*u+m*m:
        caps.append(bound(m,7,(m,)))
    b = average(7*g)
    caps.append(bound(g,b,(b,)))
    if n >= 81:
        caps.append(bound(g,7,()))
    return min(caps)


def check_large_orders():
    expected = {88:{(3,3),(4,4),(5,5),(6,6)},89:{(4,4),(5,5),(6,6)},
                90:{(4,4),(5,5)},91:{(4,4),(5,5)},92:{(5,5)}}
    for n in range(88,120):
        cases = {(m,g) for m in range(3,8) for g in range(3,m+1) if order_cap(n,m,g)>=n}
        assert cases == expected.get(n,set()), (n,cases)
    checks = [(3,3,(3,)),(4,4,(4,7)),(5,5,(5,6)),(5,5,(5,7)),(6,6,(6,6))]
    assert [general_charge(*entry) for entry in checks] == [3,11,15,16,22]
    assert all(not family_possible(n,4) for n in (89,90,91))
    assert [(s,t,d) for t in range(22,26) for s in range(88-3*t,t+1)
            for d in range(2,8) if s-1<=4*(d-1) and
            2*(d-4)*(s-d)<=(d-2)*d*(25-t)] == [(22,22,7),(13,25,4)]
    print("First-pass order-table and all tagged prefix bounds verified.")

def check_girth_five():
    assert [rank_charge(r, r) for r in range(3,8)] == [3,7,13,21,31]
    assert [rank_charge(5,5,(5,7),True,i) for i in range(2,7)] == [10,12,14,15,16]
    assert all(not family_possible(n,5) for n in range(85,93))
    candidates = [(s+t,s,t,d) for t in range(1,32) for s in range(1,t+1)
                  for d in range(1,min(s,7)+1) if s-1 <= 5*(d-1)
                  and 2*(d-5)*(s-d) <= (d-2)*d*(31-t)]
    assert max(a for a,*unused in candidates) == 56
    print("Girth-five prefix and intersecting-family checks passed.")


def check_nearby(reps):
    for n, (threshold, den, a, b, d, e) in PLANES.items():
        maximum = max(local_planes(rows,n)[0] for rows in reps)
        assert maximum == a
        M = n*(n-15)//2
        C = comb(n,3)-(n-2)*M-21*n
        for T in range(threshold, comb(n,3)+1):
            R = Fraction((7*n+9)*T*T,7*n) - 109*T + n*18**2
            upper = Fraction(n*a+2*M*b+(3*T-28*n+14*M)*d+3*(T-C)*e,den)
            assert 3*R > upper
        print("Order", n, "threshold",threshold,"integer local maximum",maximum)


def check_order_seventeen():
    reps = tournaments(7)
    assert len(reps) == 456
    maxima = tuple(map(max, zip(*(local_planes(rows) for rows in reps))))
    assert maxima == (40896,19596)
    margins = []
    for S in range(613):
        T = 68+S
        R = Fraction(128*T*T,119)-109*T+17*18**2
        charge = min(4658+Fraction(5815*S,16), Fraction(257652+3102*S,23))
        margins.append(3*R-charge)
    assert min(margins) == Fraction(17505,476) and margins[29] == Fraction(145983,2737)
    print("Tournament classes:",len(reps),"plane maxima:",maxima)
    print("Least certificate margin:",min(margins),"at S =",margins.index(min(margins)))
    check_nearby(reps)


def prefix_instance(case, standard=True):
    """A, K, three extra feedback vertices, two centers, and rows 3, 4, 5."""
    case = int(case)
    extra = [(5,0), (0,5), (12,0), (12,5)][case]
    f, n = 15, 20
    V = range(n)
    known = {(i,i): False for i in V}
    for i in range(f):
        for j in range(12):
            known[i,j] = ((i,j)==extra or (i<5 and j==(i+1)%5)
                          or (5<=i<12 and j==5+(i-4)%7))
    for i in range(f,n):
        for j in range(f,i):
            known[i,j] = False
    for i in V:
        known[i,15] = i<5
        known[i,16] = 5<=i<12
    def edge(i,j):
        if (i,j) in known:
            return "true" if known[i,j] else "false"
        return "e%d_%d" % (i,j)
    def logical(op,terms):
        zero,one = ("false","true") if op=="and" else ("true","false")
        terms = list(terms)
        if zero in terms:
            return zero
        terms = [s for s in terms if s!=one]
        if not terms:
            return one
        return terms[0] if len(terms)==1 else "("+op+" "+" ".join(terms)+")"
    def neg(s):
        return {"true":"false","false":"true"}.get(s,"(not "+s+")")
    def atleast(terms,k):
        terms = list(terms)
        k -= terms.count("true")
        terms = [s for s in terms if s not in ("true","false")]
        if k<=0:
            return "true"
        if k>len(terms):
            return "false"
        if len(terms)==1:
            return terms[0]
        if standard:
            return "(>= (+ "+" ".join("(ite "+s+" 1 0)" for s in terms)+") "+str(k)+")"
        return "((_ at-least "+str(k)+") "+" ".join(terms)+")"
    output = ["(set-logic QF_LIA)"] if standard else []
    for i in V:
        for j in V:
            if (i,j) not in known:
                output.append("(declare-const "+edge(i,j)+" Bool)")
    def require(expr):
        if expr!="true":
            output.append("(assert "+expr+")")
    for u in (12,13,14):
        inc = [edge(i,u) for i in range(f)]
        require(atleast(inc,1))
        require(neg(atleast(inc,2)))
    for i in V:
        require(neg(atleast([edge(i,j) for j in V],8)))
    for j in range(17,n):
        require(atleast([edge(i,j) for i in range(j)],5))
        require(atleast([edge(i,j) for i in range(f)],1))
    require(neg(atleast([edge(i,j) for i in range(f) for j in range(17,20)],10)))
    for i in V:
        for j in V:
            if j>=17:
                possible = range(j)
            elif i>=15 and j<15:
                possible = range(i)
            else:
                continue
            preds = [logical("and",[edge(k,i),edge(k,j)]) for k in possible if k not in (i,j)]
            require(logical("or",[neg(edge(i,j))]+preds))
    # Enumerate each directed cycle of lengths two through four once by fixing its
    # least vertex, and exclude it. This also enforces orientation.
    for length in (2,3,4):
        for subset in combinations(V,length):
            for rest in permutations(subset[1:]):
                seq = (subset[0],)+rest
                require(neg(logical("and",[edge(i,j) for i,j in zip(seq,seq[1:]+seq[:1])])))
    return "\n".join(output)+"\n(check-sat)\n"


def check_prefix_cases():
    import ctypes
    from ctypes.util import find_library
    lib = ctypes.CDLL(find_library("z3"))
    lib.Z3_mk_config.restype = ctypes.c_void_p
    lib.Z3_mk_context.argtypes = [ctypes.c_void_p]
    lib.Z3_mk_context.restype = ctypes.c_void_p
    lib.Z3_eval_smtlib2_string.argtypes = [ctypes.c_void_p,ctypes.c_char_p]
    lib.Z3_eval_smtlib2_string.restype = ctypes.c_char_p
    for case in range(4):
        ctx = lib.Z3_mk_context(lib.Z3_mk_config())
        result = lib.Z3_eval_smtlib2_string(ctx,prefix_instance(case,False).encode()).decode().strip()
        print("Extra feedback edge case",case,result)
        assert result == "unsat"


if __name__ == "__main__":
    import sys
    if sys.argv[1:2] == ["--emit-smt"] and len(sys.argv)==3:
        print(prefix_instance(sys.argv[2]))
        sys.exit()
    if sys.argv[1:] == ["--check-smt"]:
        check_prefix_cases()
        sys.exit()
    if sys.argv[1:]:
        sys.exit("Use no arguments, --check-smt, or --emit-smt 0 to 3.")
    check_large_orders()
    check_girth_five()
    check_example()
    check_order_seventeen()
    print("All exact checks passed.")
