#!/usr/bin/env python3
"""Exact checks for order-23 sign-matrix Gram bounds. Run with Python 3.10+.

The output certifies sharp maxima for the congruence relaxation and excludes
all threshold candidates whose deletion of one vertex leaves Ehlich blocks.
All decisions use integer arithmetic. There are no third-party dependencies.
"""

from collections import Counter
from functools import cache
from itertools import product
from math import isqrt, lcm, prod

N = 23
TARGET = 662671875
SQUARE = (2**22 * TARGET)**2
SCALE = 4**22
COLUMN_PRIME = 1000003
SPAN_PRIME = 101


@cache
def partitions(n, smallest=1):
    if n == 0:
        return ((),)
    return tuple((v,) + rest for v in range(smallest, n + 1)
                 for rest in partitions(n - v, v))


def determinant(matrix):
    """Fraction-free Gaussian elimination, including row swaps."""
    a = [row[:] for row in matrix]
    n = len(a)
    if not n:
        return 1
    last = sign = 1
    for i in range(n - 1):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, n):
            for h in range(i + 1, n):
                a[j][h] = (pivot*a[j][h] - a[j][i]*a[i][h]) // last
        last = pivot
    return sign*a[-1][-1]


def adjugate(K):
    r = len(K)
    return [[(-1)**(i+j) * determinant(
        [[K[a][b] for b in range(r) if b != i] for a in range(r) if a != j])
        for j in range(r)] for i in range(r)]


def quad(A, v):
    return sum(x*y*A[i][j] for i, x in enumerate(v) for j, y in enumerate(v))


def block_data(b):
    L = lcm(*(5+s for s in b))
    P = prod(5+s for s in b)
    beta = [s*L//(5+s) for s in b]
    R = 4*L - sum(beta)
    m = sum(b)
    det = 4**m * 5**(m-len(b)) * P * R // (4*L)
    return L, P, beta, R, det


def matrix_from_blocks(K, b, connections):
    """connections[j][a] is the vector from free row a of block j to K."""
    r = len(K)
    free = [(j, v) for j, group in enumerate(connections) for v in group]
    assert tuple(map(len, connections)) == b
    A = [K[i][:] + [v[i] for _, v in free] for i in range(r)]
    for index, (group, v) in enumerate(free):
        A.append(list(v) + [23 if index == j else 3 if h == group else -1
                            for j, (h, _) in enumerate(free)])
    return A


def verify_relaxed_winner(K, b, vectors, expected):
    G = matrix_from_blocks(K, b, [[v]*s for v, s in zip(vectors, b)])
    assert determinant(G) == expected
    assert all(determinant([row[:m] for row in G[:m]]) > 0
               for m in range(1, len(G) + 1))


def pinned_maximum(K, m, threshold):
    """Largest typed-block determinant >= threshold; zero if none.

    At a relaxed maximum exceeding 20 times the deletion bound, each new
    row's projection onto K has squared length <3. Free 3-pairs are twins.
    This bounds the search to the profiles enumerated here.
    """
    r = len(K)
    detK = determinant(K)
    adj = adjugate(K)
    profiles = sorted((quad(adj, v), v)
                      for v in product((-5, -1, 3, 7), repeat=r)
                      if quad(adj, v) < 3*detK)
    mincost = profiles[0][0]
    best, witness = threshold, None
    for b in partitions(m):
        L, _, beta, R, detD = block_data(b)
        det0 = detD * detK
        if det0 < best:
            continue

        # The trace of K^{-1} X^T D^{-1} X is
        # (W + U^T adj(K) U / R) / (4 L det(K)).
        # AM-GM bounds the determinant ratio by (1 - trace/r)^r.
        scale = 4*L*detK*r
        lower, upper = 0, scale + 1
        rhs = best * scale**r
        while lower + 1 < upper:
            mid = (lower + upper) // 2
            if det0 * (scale - mid)**r >= rhs:
                lower = mid
            else:
                upper = mid
        Wmax = lower
        W0 = sum(beta)*mincost
        if W0 > Wmax:
            continue

        choices = []
        U = [0]*r

        def visit(i, W, first):
            nonlocal best, witness
            if i == len(b):
                if R*W + quad(adj, U) >= R*(Wmax + 1):
                    return
                # E is the integer matrix for the rank-one block correction.
                E = [[4*L*K[a][h] for h in range(r)] + [0]
                     for a in range(r)] + [[0]*r + [4*L]]
                for weight, j in zip(beta, choices):
                    v = profiles[j][1] + (1,)
                    for a in range(r+1):
                        for h in range(r+1):
                            E[a][h] -= weight*v[a]*v[h]
                num = detD * determinant(E)
                den = (4*L)**r * R
                if num >= den*best:
                    # Test positive definiteness in the small Schur block.
                    if not all(determinant([row[:a] for row in E[:a]]) > 0
                               for a in range(1, r+2)):
                        return
                    assert num % den == 0
                    best = num//den
                    witness = (b, [profiles[j][1] for j in choices])
                return

            for j in range(first, len(profiles)):
                cost, v = profiles[j]
                new_W = W + beta[i]*(cost-mincost)
                if new_W > Wmax:
                    break
                for h in range(r):
                    U[h] += beta[i]*v[h]
                choices.append(j)
                same = i+1 < len(b) and b[i+1] == b[i]
                visit(i+1, new_W, j if same else 0)
                choices.pop()
                for h in range(r):
                    U[h] -= beta[i]*v[h]

        visit(0, W0, 0)
    return (best, witness) if witness else (0, None)


def relaxation_checks():
    unrestricted = [1]
    for m in range(1, N+1):
        value = max(block_data(b)[-1] for b in partitions(m))
        assert value > 20*unrestricted[-1]
        unrestricted.append(value)
    assert unrestricted[23] == SCALE*505570220947265625

    from fractions import Fraction

    B21, B22, B23 = unrestricted[21:24]
    assert B21 == SCALE*1100000000000000
    assert 23*SQUARE > 9040*B21
    assert 243*(256*B21-264*63*21**20) > 6*B23
    b = Fraction(B21, SCALE)
    f = lambda n: Fraction(299,243)*n-Fraction(256,3)*b
    g = lambda n: Fraction(5,4)*n-80*b
    t = TARGET**2
    assert (Fraction(11,9)*t-88*b) > t and g(t) > t
    assert f(t) > 440099578125000000
    assert min(f(f(f(f(t)))), f(f(g(t))), g(g(t))) > 479110748291015625
    assert (Fraction(11,9)*690000000**2-88*b) > 479110748291015625
    assert SCALE*690000000**2 > 20*B22

    answers = {
        -21: 42057037353515625, -17: 197815704345703125,
        -13: 324103546142578125, -9: 418625000000000000,
        -5: 479110748291015625, 7: 474490722656250000,
        11: 408393951416015625, 15: 307279907226562500,
        19: 171148590087890625,
    }
    for a, target in answers.items():
        K = [[23, a], [a, 23]]
        prev = determinant(K)
        # With two pinned rows, deleting any free vertex preserves the pair.
        for m in range(1, 22):
            value, witness = pinned_maximum(K, m, 20*prev + 1)
            assert witness and value > 20*prev
            prev = value
            if a == -5 and m == 19:
                assert value == SCALE*1042143554687500
        assert value == SCALE*target
        verify_relaxed_winner(K, *witness, value)
        print("pair", a, "maximum normalized Gram determinant", target, flush=True)

    K = [[23, 3, 3], [3, 23, -1], [3, -1, 23]]
    # A universal deletion bound suffices for this instance.
    value, witness = pinned_maximum(K, 20, 20*unrestricted[22] + 1)
    assert witness and value == SCALE*502166381835937500
    verify_relaxed_winner(K, *witness, value)
    print("triple maximum normalized Gram determinant", value//SCALE, flush=True)

def bordered_candidates():
    """Enumerate orbits with a distinguished vertex and a block deletion."""
    allowed = tuple(range(-21, 20, 4))
    for b in partitions(22):
        L, P, beta, R, detD = block_data(b)
        weights = [L//(5+s) for s in b]
        # For column w of border entries, let U=sum_i weights_i*sum(w_i)
        # and Q=L*sum(w^2)-sum_i weights_i*sum(w_i)^2.
        # det(G)/4^22 = num*(460 L R - R Q - 5 U^2)/den.
        num = 5**(22-len(b))*P
        den = 80*L*L
        threshold = (TARGET**2*den + num-1)//num
        Qmin = 5*sum(beta)
        max_extra = (460*L*R-threshold)//R - Qmin
        if max_extra < 0:
            continue

        catalogs = {}
        for s in set(b):
            h = L//(5+s)
            square_limit = (max_extra+5*s*h)//(5*h)
            bucket = []

            def profiles(prefix=(), total=0, squares=0, first=0):
                if len(prefix) == s:
                    extra = L*squares - h*total**2 - 5*s*h
                    if extra <= max_extra:
                        bucket.append((extra, h*total, prefix))
                    return
                for j in range(first, len(allowed)):
                    v = allowed[j]
                    if squares + v*v + s-len(prefix)-1 <= square_limit:
                        profiles(prefix+(v,), total+v, squares+v*v, j)

            profiles()
            catalogs[s] = sorted(bucket)

        selected = []

        def visit(i, extra, U, first):
            if i == len(b):
                H = 460*L*R - R*(Qmin+extra) - 5*U**2
                if H < threshold:
                    return
                value, rem = divmod(num*H, den)
                if rem or isqrt(value)**2 != value:
                    return
                G = matrix_from_blocks([[23]], b,
                                       [[(z,) for z in w] for w in selected])
                assert determinant(G) == SCALE*value
                yield b, tuple(selected), G
                return
            pool = catalogs[b[i]]
            for j in range(first, len(pool)):
                cost, u, w = pool[j]
                if cost+extra > max_extra:
                    break
                selected.append(w)
                same = i+1 < len(b) and b[i+1] == b[i]
                yield from visit(i+1, extra+cost, U+u, j if same else 0)
                selected.pop()

        yield from visit(0, 0, 0, 0)


def inverse_mod(K, p):
    n = len(K)
    A = [[x % p for x in row] + [int(i==j) for j in range(n)]
         for i, row in enumerate(K)]
    for i in range(n):
        j = next(j for j in range(i, n) if A[j][i])
        A[i], A[j] = A[j], A[i]
        iv = pow(A[i][i], -1, p)
        A[i] = [v*iv % p for v in A[i]]
        for j in range(n):
            if i != j and A[j][i]:
                t = A[j][i]
                A[j] = [(a-t*b) % p for a, b in zip(A[j], A[i])]
    return [row[n:] for row in A]


class Span:
    """An incremental row-echelon basis over a prime field."""

    def __init__(self, p):
        self.p = p
        self.basis = {}

    def adjoin(self, row):
        p = self.p
        row = [x % p for x in row]
        for j, a in enumerate(row):
            if a:
                if j not in self.basis:
                    iv = pow(a, -1, p)
                    self.basis[j] = [x*iv % p for x in row]
                    return True
                w = self.basis[j]
                for i in range(j, len(row)):
                    row[i] = (row[i]-a*w[i]) % p
        return False


def lower_triangle(A):
    return [v for i, row in enumerate(A) for v in row[:i+1]]


def second_moments(t):
    return [a*b for i, a in enumerate(t) for b in t[:i+1]]


def bins_for_border(b, profiles):
    bins = []
    offset = 1
    for size, entries in zip(b, profiles):
        for v in sorted(set(entries)):
            bins.append([offset+i for i, w in enumerate(entries) if w == v])
        offset += size
    return [[0]] + sorted(bins, key=len)


def column_moments(G, bins):
    # H^T G H for the indicator matrix H of the bins
    K = [[sum(G[i][j] for i in a for j in b) for b in bins] for a in bins]
    p = COLUMN_PRIME
    Q = inverse_mod(K, p)
    sizes = list(map(len, bins))
    for i, row in enumerate(Q):
        for j in range(len(row)):
            row[j] = (20*row[j] - (pow(sizes[i], -1, p) if i == j else 0)) % p

    # The first bin is the distinguished row; switch every column to start +1.
    columns = []
    span = Span(SPAN_PRIME)
    t = [1] * len(bins)

    def visit(i, value):
        if i == len(bins):
            if value % p == 0:
                columns.append(tuple(t))
                span.adjoin(second_moments(t))
            return
        mixed = 2*sum(t[j]*Q[i][j] for j in range(i))
        for a in range(-sizes[i], sizes[i]+1, 2):
            t[i] = a
            visit(i+1, value+a*(mixed+a*Q[i][i]))

    visit(1, 3+Q[0][0])
    rejects = span.adjoin(lower_triangle(K))
    return rejects, columns, Q


def rejects_after_first_column(G, bins, columns, Q):
    # Fix one admissible first column y up to permutations inside each bin.
    # Test orthogonality and the residual second moments of all other columns.
    sizes = list(map(len, bins))
    p = COLUMN_PRIME
    for y in columns:
        plus = [(s+a)//2 for s, a in zip(sizes, y)]
        minus = [s-u for s, u in zip(sizes, plus)]
        subbins, signs = [], []
        for block, u in zip(bins, plus):
            for sub, sign in ((block[:u], 1), (block[u:], -1)):
                if sub:
                    subbins.append(sub)
                    signs.append(sign)
        target = [
            sum(G[i][j] for i in a for j in b) - len(a)*len(b)*signs[k]*signs[h]
            for k, a in enumerate(subbins) for h, b in enumerate(subbins[:k+1])
        ]
        yQ = [sum(Q[i][j]*y[i] for i in range(len(y))) for j in range(len(y))]
        span = Span(SPAN_PRIME)
        for t in columns:
            wanted = -sum(a*b for a, b in zip(yQ, t)) % p
            if wanted > N:
                wanted -= p
            if abs(wanted) > N:
                continue
            options = []
            for u, v, a in zip(plus, minus, t):
                options.append([(x, a-x) for x in range(-u, u+1, 2)
                                if abs(a-x) <= v and (v-a+x) % 2 == 0])
            for pairs in product(*options):
                if sum(x-z for x, z in pairs) != wanted:
                    continue
                refined = [a for i, pair in enumerate(pairs)
                           for a, s in zip(pair, (plus[i], minus[i])) if s]
                span.adjoin(second_moments(refined))
        if not span.adjoin(target):
            return False
    return True


def border_checks():
    classes = Counter()
    refinements = []
    for b, profiles, G in bordered_candidates():
        entries = {x for row in profiles for x in row}
        if entries - {-1, 3}:
            label = tuple(sorted(entries - {-1, 3}))
        else:
            # A 3-edge from the border must connect all of exactly one clique,
            # or none, for the full graph to be a union of cliques.
            mixed = any(len(set(w)) > 1 for w in profiles)
            joined = sum(3 in w for w in profiles)
            label = "triple" if mixed or joined > 1 else "block"
        classes[label] += 1

        bins = bins_for_border(b, profiles)
        rejects, columns, Q = column_moments(G, bins)
        if not rejects:
            assert rejects_after_first_column(G, bins, columns, Q)
            refinements.append(len(columns))

    assert classes == {"block": 50, "triple": 258, (-5,): 274,
                       (7,): 49, (-5, 7): 1}
    assert sorted(refinements) == [93, 187, 735]
    print("distinguished borderline cases", sum(classes.values()), dict(classes))
    print("first-column refinements", sorted(refinements))



def verify_two_vertices(program, edges):
    import json
    import subprocess

    for edge in edges:
        count = 0
        unresolved = 0
        with subprocess.Popen([program, str(edge)], stdout=subprocess.PIPE,
                              text=True) as proc:
            for line in proc.stdout:
                result = json.loads(line)
                if "summary" in result:
                    assert result["summary"] == edge and result["survivors"] == count
                    print("two deletions", result, "unresolved", unresolved, flush=True)
                    continue
                count += 1
                K = [[23, edge], [edge, 23]]
                blocks = [[tuple(v) for v in g] for g in result["blocks"]]
                b = tuple(map(len, blocks))
                G = matrix_from_blocks(K, b, blocks)
                assert determinant(G) == SCALE * result["value"]**2
                extra = []
                offset = 2
                for g in blocks:
                    for v in sorted(set(g)):
                        extra.append([offset+i for i, w in enumerate(g) if w == v])
                    offset += len(g)
                bins = [[0], [1]] + sorted(extra, key=len)
                rejects, columns, Q = column_moments(G, bins)
                assert not rejects
                if not rejects_after_first_column(G, bins, columns, Q):
                    unresolved += 1
                    print("survives first-column refinement", result, flush=True)
            assert proc.wait() == 0
        assert unresolved == 0


def verify_high_band(program, cutoff, mode=None, seeds=None):
    import json
    import subprocess

    n_square = 0
    exceptional = 0
    refined = 0
    unresolved = 0
    args = [program, str(cutoff)] + ([mode] if mode else [])
    with subprocess.Popen(args, stdin=subprocess.PIPE if seeds is not None else None,
                          stdout=subprocess.PIPE, text=True) as proc:
        if seeds is not None:
            # Consume the verifier's output while it reads its possibly large seed list.
            from threading import Thread
            def feed():
                try:
                    proc.stdin.write(seeds)
                finally:
                    proc.stdin.close()
            writer = Thread(target=feed)
            writer.start()
        for line in proc.stdout:
            result = json.loads(line)
            if "cutoff" in result:
                assert result["cutoff"] == cutoff and result["squares"] == n_square
                assert result.get("exceptional_squares", 0) == exceptional
                print("high band", result, "refined", refined,
                      "unresolved", unresolved, flush=True)
                continue
            graph = result["graph"]
            G = [[23 if i==j else 3 if (graph[i]>>j)&1 else -1
                  for j in range(N)] for i in range(N)]
            endpoints = {}
            changes = result.get("exceptions", [])
            if "exception" in result:
                changes = [result["exception"]]
            if changes:
                exceptional += 1
                for i, j, value in changes:
                    G[i][j] = G[j][i] = value
                    endpoints[i] = i+1
                    endpoints[j] = j+1
            else:
                n_square += 1
            assert determinant(G) == SCALE*result["value"]**2
            classes = {}
            for i, mask in enumerate(graph):
                classes.setdefault((mask | (1<<i), endpoints.get(i, 0)), []).append(i)
            bins = sorted(classes.values(), key=len)
            if len(bins[0]) > 1:
                bins = [[bins[0][-1]], bins[0][:-1]] + bins[1:]
            rejects, columns, Q = column_moments(G, bins)
            if not rejects:
                refined += 1
                if not rejects_after_first_column(G, bins, columns, Q):
                    unresolved += 1
                    print("survives first-column refinement", result, flush=True)
        if seeds is not None:
            writer.join()
        assert proc.wait() == 0
    assert unresolved == 0

if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "--two":
        executable = sys.argv[2] if len(sys.argv) > 2 else "./verify_two_vertices"
        edges = list(map(int, sys.argv[3:])) or [7, -5, 3, -1]
        verify_two_vertices(executable, edges)
    elif len(sys.argv) > 1 and sys.argv[1] in ("--high", "--two-sevens", "--four-minus", "--mixed", "--one-of-each", "--simple"):
        executable = sys.argv[2] if len(sys.argv) > 2 else "./verify_high_band"
        cutoff = int(sys.argv[3]) if len(sys.argv) > 3 else 690000000
        modes = {"--two-sevens": 698675100, "--mixed": 698906515, "--four-minus": 693002646,
                 "--one-of-each": 691440705}
        if sys.argv[1] in modes:
            verify_high_band(executable, modes[sys.argv[1]], sys.argv[1])
        else:
            verify_high_band(executable, cutoff, "--simple" if sys.argv[1] == "--simple" else None)
    else:
        relaxation_checks()
        border_checks()
