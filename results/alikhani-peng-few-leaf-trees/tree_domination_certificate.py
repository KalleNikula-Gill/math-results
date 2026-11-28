#!/usr/bin/env python3
"""Exact certificates for unimodality of domination polynomials of trees.

Run with Python 3.10 or later. No external packages are used.

    python3 tree_domination_certificate.py --leaves 4
    python3 tree_domination_certificate.py --leaves 5
    python3 tree_domination_certificate.py --leaves 6
    python3 tree_domination_certificate.py --leaves 6 --shape 1
    python3 tree_domination_certificate.py --defects 8
    python3 tree_domination_certificate.py --defects 10
    python3 tree_domination_certificate.py --pair-clauses
    python3 tree_domination_certificate.py --three-clauses
    python3 tree_domination_certificate.py --connected-defects 12 --jobs 4
    python3 tree_domination_certificate.py --repeated-branches
    python3 tree_domination_certificate.py --proof

A shape consists of a tree on branch vertices and the number of pendant arms
at each branch vertex. Every edge of the resulting tree can be subdivided
independently. The analytic deletion bound in the accompanying proof covers
orders above the finite cutoff printed for each shape. The independent
--defects calculation checks small incidence forests for the cherry bound.
"""

import argparse
from itertools import product
from math import comb


PROOF = "Domination polynomials of trees. Proof accompanying the exact verifier\n====================================================================\n\nWrite a_r=d_(n-r). A hole is a vertex omitted from the dominating set.\nEvery subset of a feasible hole set is feasible. Conclusions about\nunimodality or ordinary log-concavity are invariant under reversal.\n\nThe all-tree question remains unresolved here. The subdivision proof covers every tree with at most six leaves.\n\n1. Rank comparisons\n-------------------\n\nFor a polynomial p with contiguous support starting at zero, put\nR_p(k)=(k+1)p_(k+1)/p_k, with rate zero from the largest supported rank\nonward. R decreasing is equivalent to log-concavity of k!p_k. Call this\nthe factorial inequality. The rank rate of a hereditary family is the\nmean number of elements that can be added to a uniform rank-k set.\n\nWe use the following elementary coupling. Independent coordinate weights\nwith log-concave coefficient lists, conditioned on a given sum, admit a\ncoupling from sum k to sum k+1 in which precisely one coordinate rises\nby one. For the last coordinate t the likelihood ratio is proportional\nto b_(k+1-t)/b_(k-t), which increases with t by log-concavity of the\nother-coordinate convolution b. The complementary sum also increases\nstochastically by the same argument. Common quantiles thus give increments\nzero or one for the last coordinate. Couple the remaining coordinates\ninductively. Convolution preserves ordinary log-concavity because the\nToeplitz matrix of a log-concave list with interval support has nonnegative\n2-by-2 minors. Matrix multiplication and the 2-by-2 minor expansion\npreserve this property. Under the coupling, R of a product equals the\nmean sum of the component rates, by summing the possible predecessor\ncoordinates at rank k+1. A common lower or upper bound for the component\nrate drops therefore holds for the product.\n\nWrite p <=_lr q if q_k p_j >= p_k q_j for j<k. All supports here are\nintervals. One-step ratios suffice with the corresponding ordering of\nthe endpoints. Convolution by a log-concave sequence preserves this\norder, by the same 2-by-2 minor expansion. In particular p <=_lr y p for\na log-concave p. A positive combination of polynomials each below a\nfixed upper comparison is also below it.\n\nSuppose the hole enumerator is a sum of sectors a^s, where a^s is y^h\ntimes a polynomial satisfying the factorial inequality. At rank r beyond\nevery sector's initial degree, weight sectors by a^s_r/a_r, let\nZ_s=(r+1)a^s_(r+1)/a^s_r and mu=E Z_s. Positive terms at r+1 have a\npositive predecessor. The rates within each shifted sector decrease,\nsince their extra factor (r+1)/(r+1-h) decreases with r. Reweighting\nsectors at r+1 by Z_s gives\n    mu_(r+1) <= E[Z_s^2]/mu = mu + Var(Z_s)/mu.\nAt a return from a weak descent to a strict rise, a_(r+1)<=a_r and\na_(r+2)>a_(r+1), hence 0<mu<=r+1 and some Z_s>r+2. Ruling out every\nsuch pair rules out a second rise, including a rise after a plateau.\n\n2. A finite cutoff for a prescribed leaf skeleton\n--------------------------------------------------\n\nAssume there is a branching vertex. Let L be the leaf count, B the set\nof vertices of degree at least 3, and q=sum_(v in B) deg(v)=L+2|B|-2.\nFreeze B and, at each branching vertex, all but at most one of its\nneighbors that were unfrozen. The resulting fixed set has size at most\nq. Every fixed vertex has at most one unfixed neighbor. The unfixed\ncomponents are paths. With all fixed vertices selected, feasible holes\non each path are words with runs of at most two holes. The endpoint cap\nis 1 at an original leaf, 2 at a boundary adjoining a fixed vertex.\nA feasible change of fixed states can tighten an endpoint cap to 1 or\n0 only next to an omitted fixed vertex. There are at most h such\nendpoints when h fixed vertices are omitted. A one-vertex component is\nhandled directly: it is free unless a neighboring fixed vertex requires\nit, or all its neighbors are omitted. In either case impose cap zero at\none neighboring omitted fixed vertex. This includes an isolated free\nleaf next to an omitted fixed vertex.\n\nHere are the needed path facts for any caps alpha,beta in {0,1,2}.\nWith k>=1 selected vertices, the k+1 hole gaps have prescribed sum m-k\non a path of length m vertices. Their caps are alpha, then k-1 copies of\n2, then beta. All admissible vectors are equally likely. The all-hole\nword is allowed precisely when m<=min(alpha,beta). To increase k by one,\ninsert an additional interior gap X in {0,1,2}. Given X, couple the old\ngap vector to its coordinatewise reduction of total size 1+X by the\nrank coupling above for the capped uniform gap variables. This gives\nthe correct marginal laws at both ranks. A selected vertex can be\nomitted if the adjoining gaps after merging with one extra hole meet\nthe run cap, using the endpoint cap when it is the first or last choice.\nFor k>=2 the expected number of deletable selected vertices equals the\ntwo end probabilities plus k-2 copies of the probability that two\ninterior gaps have sum <=1. The probabilities of any tracked tests\nincrease weakly as k increases: insert the extra gap and project onto\nthe original gap coordinates before testing. The interior gaps are\nexchangeable. For k=1, deletion is possible only if the entire path\nfits in its endpoint caps, in which case all subsets of the path work.\nThis proves the factorial inequality for every capped path.\n\nThe same coupling bounds the increase of the mean number of deletions\nby 6. Shrinking existing gaps changes at most two adjacent tests per\nunit. At most two extra successes arise when insertion splits one test\ninto two tests. For X=0,1 this gives at most 2(1+X)+2<=6. For X=2\nboth new tests fail, so the bound is again 6. At k=0,1 the increase is\nat most two. This bound also holds for products of paths.\n\nTightening one endpoint of a path moves its polynomial downward in\nlikelihood-ratio order. The ratio of tight to broad counts, conditioned\non k selected vertices, is the probability that the first gap fits\nthe tighter cap. It increases with k by the gap coupling. At k=0 the\nsame claim follows from the all-hole rule. If P0 forbids a hole in\nthe first position and P is the broad polynomial, then P <=_lr y P0.\nIndeed P=P0+yQ, where Q is the shorter path with the left cap reduced\nby one from the broad cap. P0 is the shorter path with left cap 2.\nIf an all-hole shorter path violates the far endpoint cap after its\ninitial hole is restored, remove its top coefficient in Q. Thus\nQ <=_lr P0. For broad cap zero the assertion follows directly from\nlog-concavity. It follows that for any tightened polynomial P' one has\nP' <=_lr P <=_lr y P'. Apply this inside the path products. If P is\nthe all-selected fixed-state reference, each feasible sector a^s obeys\n    P <=_lr a^s <=_lr y^q P.\n\nLet u(k) denote the reference path mean number of deletable selected\nvertices at selected rank k. If its consecutive increases are bounded\nby c, the product rate drops are at most c. At a putative return index\nr>=q, likelihood-ratio comparison gives R_P(r)<=mu<=r+1 and a range\nwidth for Z_s of at most\n    W=(c+1)q(r+1)/(r+1-q).\nIndeed the upper rate is bounded by (r+1)R_P(r-q)/(r+1-q). Beyond the\nreference support use rate zero. If W+W^2/4<=r+2, a return is impossible:\nsome Z_s>r+2 would imply mu>r+2-W>=W^2/4>=Var(Z_s).\n\nOne also has 3r>=n-q-L/2-1 at a putative weak descent. To see this,\nin a reference path give each hole run of length a a charge of a/2\nat each side. A selected vertex blocked by a triple of holes receives\nat least one unit, either from a double run or from its two neighbors.\nAn endpoint pair constraint can additionally block at most one selected\nvertex, which already receives at least one half. Consequently at most\nr+L/2 selected vertices are blocked among n-|fixed|-r. This gives\nR_P(r)>=n-q-2r-L/2. The same lower bound continues above terminal rank\nbecause its right side decreases. Combine with R_P(r)<=mu<=r+1.\nThe latter comparison uses P <=_lr a^s and holds also if r<q,\nprovided all positive rank-r sectors are included. New sectors at r+1\nonly increase mu, so there is no circular assumption about r>=q.\n\nFor n>=48q^2 the rank bound yields r+1>=46q since q>=3 and L<=q.\nWith c=6 one has W<7.2q and\n    7.2q+(7.2q)^2/4 <= 16q^2-q/2+5/3 <= r+2\nfor q>=3. Below order 48q^2 the verifier checks c=2 for reference\npaths with first cap 2 and last cap e=1,2. If p_(m,k) counts selected\nsets, p_(m,0)=[m<=e] and p_(m,k)=sum_(i=1..3)p_(m-i,k-1).\nNegative lengths contribute zero. Hence\nu(k)=(m-k+1)p_(m,k-1)/p_(m,k) at positive ranks. The verifier tests\nu(k)-u(k-1)<=2 by cross multiplication for every relevant length.\nLet r0 be the first r>=q for which W+W^2/4<=r+2 with c=2. The test\ncontinues to hold at every larger r because W decreases. The only\norders still requiring a check satisfy\n    n <= floor(3(r0-1)+q+L/2+1).\nA tree without a branching vertex is a capped path, including the\nsingle-vertex case checked directly. For a path with two actual leaves\nthe caps are both 1; the two-vertex path obeys the same convention.\n\n3. Exact verification of the subdivision classes\n--------------------------------------------------\n\nSuppress degree-two vertices to obtain a skeleton. If u_e is the number\nof inserted vertices on edge e, then for u_e>=3 the domination polynomial\nin the selected-vertex variable x satisfies\n    D_u = x(D_(u-e)+D_(u-2e)+D_(u-3e)).\nIn rooted states A selected, B omitted and dominated, C omitted and\nrequiring its parent, a unary vertex applies the linear map\nM(A,B,C)=(x(A+B+C),A,B). Direct multiplication gives\nM^3=x(M^2+M+I). Joining to the rest of a rooted tree is linear in this\nincoming message. This proves the transfer on every edge.\n\nAt cutoff c, each edge has an exact count below c or an unknown count\nat least c. Let r be the number of unknown edges and t their total\nsurplus beyond c. Enumerate all surplus compositions through t=2r.\nThereafter some edge has surplus >=3, so the positive transfer propagates\ncoefficientwise lower and upper bounds for F=(1-x)D and upper bounds for\nH=(1-x)^2D. At t<=2r the optional hybrid enumeration also splits off\ncompositions with an entry >=3 and applies the transfer to them. Let a\nbe the earliest potentially negative first difference and b the latest\npotentially positive one. If a>=b, or the upper second differences are\nnonpositive at every index from a+1 through b, then all trees in that\nrow are unimodal. Exact boundary polynomials can be checked individually.\nRefining an unknown edge to an exact c or a lower bound c+1 partitions\nits possibilities exhaustively. Tree automorphisms preserve the result.\nThe integer digit sizes leave room for signs: at order n an absolute\ndifference coefficient is bounded by 4*2^n, and the same bound propagates\nsince 1/2+1/4+1/8<1. SHAPES lists every branch skeleton with 3 to 6\nleaves by the identity sum_(v in B)(deg(v)-2)=L-2.\n\nThe exact finite order cutoffs for the skeletons in SHAPES are\n    L=3: 101\n    L=4: 163,330\n    L=5: 242,433,681\n    L=6: 331,552,552,827,827,1156,1156.\nFor the four-leaf tree with separated branching vertices there are 63\nlength patterns at cutoff two. All 6159 boundary polynomials and all\n16029 propagated rows passed. For a four-arm star the counts are 15,\n725 and 1490. Independent integer implementations agreed on the\nsix-leaf subdivision certificates as well.\n"


# Indices of branch vertices start at zero.
SHAPES = {
    3: [([3], [])],
    4: [([4], []), ([2, 2], [(0, 1)])],
    5: [([5], []), ([3, 2], [(0, 1)]), ([2, 1, 2], [(0, 1), (1, 2)])],
    6: [
        ([6], []),
        ([2, 4], [(0, 1)]),
        ([3, 3], [(0, 1)]),
        ([2, 2, 2], [(0, 1), (1, 2)]),
        ([3, 1, 2], [(0, 1), (1, 2)]),
        ([2, 1, 1, 2], [(0, 1), (1, 2), (2, 3)]),
        ([0, 2, 2, 2], [(0, 1), (0, 2), (0, 3)]),
    ],
}


def finite_cutoff(leaves, q):
    """Find the first r at which W + W^2/4 <= r+2 for W=3q(r+1)/(r+1-q)."""
    r = q
    while True:
        w_num = 3 * q * (r + 1)
        w_den = r + 1 - q
        if 4 * (r + 2) * w_den**2 >= 4 * w_num * w_den + w_num**2:
            break
        r += 1
    return (6 * (r - 1) + 2 * q + leaves + 2) // 2


def check_path_increments(nmax, cap):
    """Verify M(k)-M(k-1) <= 2 with exact coefficients of E_cap(z) f(z)^k."""
    previous = ([], [], [1])
    checks = 0
    for m in range(1, nmax + 1):
        padded = [a + [0] * (m - len(a)) for a in previous]
        p = [int(m <= cap)] + [a + b + c for a, b, c in zip(*padded)]
        for k in range(1, m + 1):
            if p[k - 1] == 0:
                continue
            checks += 1
            factor = m - k + 1
            prior = p[k - 2] if k >= 2 else 0
            if p[k - 1] * (factor * p[k - 1] - 2 * p[k]) > (factor + 1) * prior * p[k]:
                raise AssertionError(("path increment", cap, m, k))
        previous = previous[1], previous[2], p
    return checks


class Packed:
    """Signed polynomial evaluation at 2^bits with coefficientwise comparisons.

    Each coefficient stays strictly smaller in magnitude than half a digit.
    Adding half a digit to every coordinate exposes its sign without a carry.
    """

    def __init__(self, bits, max_degree):
        self.bits = bits
        self.base = 1 << bits
        self.mask = self.base - 1
        self.half = self.base >> 1
        self.ones, self.bias = [], []
        v = 0
        for _ in range(max_degree + 1):
            v = (v << bits) + 1
            self.ones.append(v)
            self.bias.append(v * self.half)

    def extreme(self, a, b, degree, maximum):
        bias = self.bias[degree]
        flags = ((bias + a - b) & bias) >> (self.bits - 1)
        mask = (flags << self.bits) - flags
        if not maximum:
            a, b = b, a
        return (((bias + a) & mask) | ((bias + b) & ~mask)) - bias

    def convert(self, a, degree, target):
        a += self.bias[degree]
        out = 0
        for k in range(degree + 1):
            out += ((a & self.mask) - self.half) << (k * target.bits)
            a >>= self.bits
        return out

    def unimodal(self, poly, n):
        diff = poly - (poly << self.bits)
        neg = (self.bias[n] - diff - self.ones[n]) & self.bias[n]
        pos = (self.bias[n] + diff - self.ones[n]) & self.bias[n]
        return not neg or pos < ((neg & -neg) << self.bits)

    def certified(self, bounds, n):
        lower, upper, second = bounds
        bias, ones = self.bias[n], self.ones[n]
        neg = (bias - lower - ones) & bias
        if not neg:
            return True
        after_first_negative = (neg & -neg) << self.bits
        pos = (bias + upper - ones) & bias
        if pos < after_first_negative:
            return True
        second_pos = ((bias + second - ones) & bias) & -after_first_negative
        return not second_pos or pos < (second_pos & -second_pos)


class Shape:
    def __init__(self, arms, links):
        b = len(arms)
        edges = list(links)
        vertex_count = b
        for u, count in enumerate(arms):
            for _ in range(count):
                edges.append((u, vertex_count))
                vertex_count += 1
        self.edges = len(edges)
        self.vertices = vertex_count
        self.q = sum(arms) + 2 * len(links)
        self.adj = [[] for _ in range(vertex_count)]
        for e, (u, v) in enumerate(edges):
            self.adj[u].append((v, e))
            self.adj[v].append((u, e))
        degree = [len(row) for row in self.adj]
        layer = [i for i, d in enumerate(degree) if d == 1]
        remain = vertex_count
        while remain > 2:
            remain -= len(layer)
            following = []
            for u in layer:
                for v, _ in self.adj[u]:
                    degree[v] -= 1
                    if degree[v] == 1:
                        following.append(v)
            layer = following
        self.centers = layer

    def signature(self, labels):
        """Canonical signature of a tree whose edges have the given labels."""
        def rooted(u, parent):
            return tuple(sorted((labels[e], rooted(v, u))
                                for v, e in self.adj[u] if v != parent))

        if len(self.centers) == 1:
            return rooted(self.centers[0], -1)
        u, v = self.centers
        middle = next(e for w, e in self.adj[u] if w == v)
        return labels[middle], tuple(sorted((rooted(u, v), rooted(v, u))))

    def polynomial_evaluator(self, cutoff, pack):
        x = pack.base

        # A message stores (A+B+C, A+B, B) in the usual rooted recurrence.
        def extend(t):
            h, d, b = t
            a = x * h
            return a + d, a + d - b, d - b

        paths = [None, (x + 1, x, 0)]
        for _ in range(cutoff + 2 * self.edges):
            paths.append(extend(paths[-1]))

        def build(u, parent, incoming):
            children = [build(v, u, e) for v, e in self.adj[u] if v != parent]
            if not children:
                return [incoming], lambda labels: paths[labels[incoming] + 1]
            deps = [e for d, _ in children for e in d]
            if incoming >= 0:
                deps.append(incoming)
            cache = {}

            def evaluate(labels):
                key = None
                if incoming >= 0:
                    key = tuple(labels[e] for e in deps)
                    if key in cache:
                        return cache[key]
                h = d = b = 1
                for _, child in children:
                    ch, cd, cb = child(labels)
                    h *= ch
                    d *= cd
                    b *= cb
                a = x * h
                if incoming < 0:
                    return a + d - b
                result = a + d, a + d - b, d - b
                for _ in range(labels[incoming]):
                    result = extend(result)
                cache[key] = result
                return result

            return deps, evaluate

        return build(self.centers[0], -1, -1)[1]


def allocations(total, parts, cap=None):
    if parts == 0:
        if total == 0:
            yield ()
        return
    if parts == 1:
        if cap is None or total <= cap:
            yield (total,)
        return
    highest = total if cap is None else min(total, cap)
    for first in range(highest + 1):
        for tail in allocations(total - first, parts - 1, cap):
            yield (first,) + tail


def certify_classes(shape, nmax, cutoff, classes, hybrid):
    s = shape.edges
    small = Packed(max(48, s * cutoff + 3 * s + 12), s * cutoff + 3 * s + 5)
    wide = Packed(nmax + 5, nmax + 3)
    graph = shape.polynomial_evaluator(cutoff, small)
    failures = []
    stats = dict(classes=0, anchors=0, propagated=0, tested=0, fallback=0)

    for labels, low, high in classes:
        stats["classes"] += 1
        variable = [i for i, a in enumerate(labels) if a == cutoff]
        r = len(variable)
        n0 = shape.vertices + sum(labels)
        short = []
        rows = []

        def base_polynomials(total, bound):
            for increments in allocations(total, r, bound):
                v = list(labels)
                for e, count in zip(variable, increments):
                    v[e] += count
                yield v, graph(v)

        for t in range(min(2 * r, high - n0) + 1):
            n = n0 + t
            cap = 2 if hybrid and t > r else None
            extrema = None
            for v, p in base_polynomials(t, cap):
                stats["anchors"] += 1
                if not small.unimodal(p, n):
                    raise AssertionError(("tree", v, n))
                f = p - (p << small.bits)
                second = f - (f << small.bits)
                if extrema is None:
                    extrema = [f, f, second]
                else:
                    for j, value in enumerate((f, f, second)):
                        extrema[j] = small.extreme(extrema[j], value, n + 2, j != 0)
            if cap is not None and t >= 3:
                # At least one increment above two permits a transfer step.
                for j in range(3):
                    inherited = sum(short[-i][j] for i in (1, 2, 3)) << small.bits
                    extrema[j] = small.extreme(extrema[j], inherited, n + 2, j != 0)
            short.append(extrema)
            row = [small.convert(p, n + 2, wide) for p in extrema]
            rows.append(row)
            if cap is not None and t >= 3 and n >= low and not wide.certified(row, n):
                for v, p in base_polynomials(t, None):
                    stats["fallback"] += 1
                    if not small.unimodal(p, n):
                        raise AssertionError(("tree", v, n))

        if not r:
            continue
        first = last = None
        for t in range(2 * r + 1, high - n0 + 1):
            n = n0 + t
            row = [sum(rows[-i][j] for i in (1, 2, 3)) << wide.bits for j in range(3)]
            rows[-3] = None
            rows.append(row)
            stats["propagated"] += 1
            if n >= low:
                stats["tested"] += 1
                if not wide.certified(row, n):
                    if first is None:
                        first = n
                    last = n
        if first is not None:
            failures.append((labels, first, last))
    return failures, stats


def refine(shape, failures, cutoff):
    new = {}
    for labels, low, high in failures:
        indices = [i for i, x in enumerate(labels) if x == cutoff]
        for bits in product((0, 1), repeat=len(indices)):
            child = list(labels)
            for e, bit in zip(indices, bits):
                child[e] += bit
            signature = shape.signature(child)
            if signature in new:
                v, a, b = new[signature]
                new[signature] = v, min(a, low), max(b, high)
            else:
                new[signature] = child, low, high
    return list(new.values())


def verify(leaves, only):
    specs = SHAPES[leaves]
    if only is not None:
        if not 1 <= only <= len(specs):
            raise ValueError("shape number out of range")
        specs = [specs[only - 1]]
    shapes = [Shape(arms, links) for arms, links in specs]
    max_order = 48 * max(s.q for s in shapes) ** 2
    for cap in (1, 2):
        count = check_path_increments(max_order, cap)
        print("path", cap, max_order, count, flush=True)

    for shape, (arms, links) in zip(shapes, specs):
        nmax = finite_cutoff(leaves, shape.q)
        print("shape", arms, links, "through order", nmax, flush=True)
        if leaves == 4:
            cutoff = 2
            unique = {}
            for labels in product(range(3), repeat=shape.edges):
                unique.setdefault(shape.signature(labels), (labels, 0, nmax))
            fails, stats = certify_classes(shape, nmax, cutoff, unique.values(), False)
            print("cutoff", cutoff, stats, flush=True)
            if fails:
                raise AssertionError(("unresolved classes", fails))
        else:
            classes = [([0] * shape.edges, 0, nmax)]
            for cutoff in range(5):
                fails, stats = certify_classes(shape, nmax, cutoff, classes, leaves >= 6)
                print("cutoff", cutoff, stats, "unresolved", len(fails), flush=True)
                if not fails:
                    break
                classes = refine(shape, fails, cutoff)
            else:
                raise AssertionError(("unresolved classes", fails))
    print("All requested finite certificates passed.")



def largest_cherry_case(r):
    """Largest active cherry count still requiring a finite check."""
    spread = max(0, r - 2) ** 2
    t = 0
    while 3 * spread > 6 + 2 * t and 5 * spread > 8 * t - 4:
        t += 1
    return t - 1


def merge_components(components, mask):
    union = 0
    for i, block in enumerate(components):
        if mask >> i & 1:
            if union & block:
                return None
            union |= block
    return [union if union & block else block for block in components]


def verify_defects(rmax):
    """Enumerate the remaining incidence forests after independent stars are removed.

    The uncovered interior vertices are labeled. A support records its leaf
    count and the nonempty subset of uncovered vertices adjacent to it.
    Support-to-support edges have no effect on the polynomial.
    """
    tmax = largest_cherry_case(rmax)
    nmax = max(0, 3 * tmax + 4 * rmax + 4)
    packed = Packed(nmax + 5, nmax + 3)
    x = packed.base
    stars = [(1 + x) ** ell + x for ell in range(rmax + 4)]
    cherry_terms = [[stars[2] ** (t - h) << (h * packed.bits) for h in range(t + 1)]
                    for t in range(tmax + 1)]
    counts = {}
    largest = 0
    panel_rows = repetitions = 0

    # Zero or one uncovered vertex is covered by the log-concavity proof.
    for u in range(2, rmax // 2 + 1):
        k = 1 << u
        edges = [(1 << i) | (1 << j) for i in range(u) for j in range(i + 1, u)]
        types = [(cost, ell, mask)
                 for cost in range(1, rmax - 2 * u + 1)
                 for ell in ((1, 3) if cost == 1 else (cost + 2,))
                 for mask in range(1, k)]
        shared_types = [mask for mask in range(k) if mask.bit_count() >= 2]
        for graph in range(1 << len(edges)):
            comp = [1 << i for i in range(u)]
            neighborhoods = comp[:]
            degree = [0] * u
            for e, mask in enumerate(edges):
                if graph >> e & 1:
                    comp = merge_components(comp, mask)
                    if comp is None:
                        break
                    for i in range(u):
                        if mask >> i & 1:
                            neighborhoods[i] |= mask
                            degree[i] += 1
            if comp is None:
                continue

            defects, shared = [], []
            single = [0] * u

            def add_defects(start, cost, partition):
                r = 2 * u + cost
                limit = largest_cherry_case(r)
                size = u + sum(ell + 1 for _, ell in defects)
                deg = degree[:]
                for mask, _ in defects:
                    for i in range(u):
                        deg[i] += (mask >> i) & 1

                # Inclusion-exclusion for an undominated uncovered vertex.
                # A forced omitted vertex contributes x in the hole variable.
                base_terms = []
                for bad in range(k):
                    closed = 0
                    for i in range(u):
                        if bad >> i & 1:
                            closed |= neighborhoods[i]
                    num = closed.bit_count()
                    term = (1 + x) ** (u - num) << (num * packed.bits)
                    for mask, ell in defects:
                        term *= x if bad & mask else stars[ell]
                    base_terms.append(-term if bad.bit_count() & 1 else term)

                def add_shared(start_mask, blocks):
                    if len(shared) > limit:
                        return
                    forced = [sum(bool(bad & mask) for mask in shared) for bad in range(k)]
                    degrees = deg[:]
                    for mask in shared:
                        for i in range(u):
                            degrees[i] += (mask >> i) & 1

                    def add_single(i, t):
                        nonlocal largest
                        if i == u:
                            n = size + 3 * t
                            p = 0
                            for bad in range(k):
                                h = forced[bad] + sum(single[j] for j in range(u) if bad >> j & 1)
                                p += base_terms[bad] * cherry_terms[t][h]
                            if not packed.unimodal(p, n):
                                raise AssertionError(("incidence profile", u, graph, defects, shared, single))
                            largest = max(largest, n)
                            counts[r] = counts.get(r, 0) + 1
                            return
                        for count in range(max(0, 2 - degrees[i]), limit - t + 1):
                            single[i] = count
                            add_single(i + 1, t + count)
                        single[i] = 0

                    def panel():
                        # Record exactly which domination requirements are already met.
                        # Adding a private cherry at i takes P[J] to
                        # x P[J] + (1+x)^2 P[J union {i}].
                        nonlocal largest, panel_rows, repetitions
                        minimal = [max(0, 2 - d) for d in degrees]
                        initial = len(shared) + sum(minimal)
                        if initial > limit:
                            return
                        subset_sum = []
                        for bad in range(k):
                            h = forced[bad] + sum(minimal[j] for j in range(u) if bad >> j & 1)
                            subset_sum.append(base_terms[bad] * cherry_terms[initial][h])
                        for i in range(u):
                            for mask in range(k):
                                if mask >> i & 1:
                                    subset_sum[mask] += subset_sum[mask ^ (1 << i)]
                        rows = []
                        for exempt in range(k):
                            p = subset_sum[(k - 1) ^ exempt]
                            first = p - (p << packed.bits)
                            rows.append((first, first, first - (first << packed.bits)))
                        kernel = (1 + x) ** 2
                        for t in range(initial, limit + 1):
                            n = size + 3 * t
                            ways = comb(t - initial + u - 1, u - 1)
                            counts[r] = counts.get(r, 0) + ways
                            largest = max(largest, n)
                            if t > initial:
                                multiplied = [tuple(value * kernel for value in old) for old in rows]
                                new = []
                                for exempt, old in enumerate(rows):
                                    branch = list(multiplied[exempt | 1])
                                    for i in range(1, u):
                                        other = multiplied[exempt | (1 << i)]
                                        branch = [packed.extreme(a, b, n + 2, j != 0)
                                                  for j, (a, b) in enumerate(zip(branch, other))]
                                    new.append(tuple(value + (a << packed.bits)
                                                     for value, a in zip(branch, old)))
                                rows = new
                            panel_rows += 1
                            if packed.certified(rows[0], n):
                                continue
                            for increments in allocations(t - initial, u):
                                v = [a + b for a, b in zip(minimal, increments)]
                                p = 0
                                for bad in range(k):
                                    h = forced[bad] + sum(v[j] for j in range(u) if bad >> j & 1)
                                    p += base_terms[bad] * cherry_terms[t][h]
                                repetitions += 1
                                if not packed.unimodal(p, n):
                                    raise AssertionError(("incidence profile", u, graph, defects, shared, v))

                    if rmax >= 9:
                        panel()
                    else:
                        add_single(0, len(shared))
                    for j in range(start_mask, len(shared_types)):
                        mask = shared_types[j]
                        joined = merge_components(blocks, mask)
                        if joined is not None:
                            shared.append(mask)
                            add_shared(j + 1, joined)
                            shared.pop()

                add_shared(0, partition)
                for j in range(start, len(types)):
                    unit, ell, mask = types[j]
                    if r + unit > rmax:
                        break
                    joined = merge_components(partition, mask)
                    if joined is not None:
                        defects.append((mask, ell))
                        add_defects(j, cost + unit, joined)
                        defects.pop()

            add_defects(0, 0, comp)
    print("incidence profiles", counts, "largest order", largest,
          "joint-state rows", panel_rows, "fallback", repetitions, flush=True)


def verify_two_clauses():
    """Check the 700 residual pairs of interacting uncovered vertices.

    Each private pool records the integer partition of its leaf count among
    its support vertices. Bounds from the single-clause rate inequality
    cover pairs in which either local leaf total is at least seven.
    """
    def multiply(a, b):
        answer = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                answer[i + j] += x * y
        return answer

    def add(a, b, shift=0):
        result = a + [0] * max(0, len(b) + shift - len(a))
        for i, value in enumerate(b):
            result[shift + i] += value
        return result

    def powers(m):
        return [comb(m, j) for j in range(m + 1)]

    def star(ell):
        result = powers(ell)
        result[1] += 1
        return result

    def verify_polynomial(p, index):
        if min(p) < 0:
            raise AssertionError(("negative count", index))
        for k in range(1, len(p) - 1):
            if p[k] * p[k] < p[k - 1] * p[k + 1]:
                raise AssertionError(("pair of clauses", index, k))

    pools = []

    def visit(parts, total, p):
        if parts:
            d = len(parts)
            omitted = [0] * d + [-1]
            at_least_one = add(p, omitted)
            one_clause = add(multiply([1, 1], p), omitted, 1)
            pools.append((tuple(parts), total, p, at_least_one, one_clause))
        for ell in range(parts[-1] if parts else 1, 7 - total):
            visit(parts + [ell], total + ell, multiply(p, star(ell)))

    visit([], 0, [1])
    adjacent = separated = 0
    for i, (a, la, pa, ha, qa) in enumerate(pools):
        for b, lb, pb, hb, qb in pools[i:]:
            base = multiply(pa, pb)
            p = add(multiply([1, 2], base), multiply(ha, hb), 2)
            verify_polynomial(p, (a, b, 0))
            adjacent += 1
            for ell in range(1, 7 - max(la, lb)):
                p = add(multiply(powers(ell + 2), base), multiply(qa, qb), 1)
                verify_polynomial(p, (a, b, ell))
                separated += 1
    if (adjacent, separated) != (435, 265):
        raise AssertionError(("pair enumeration counts", adjacent, separated))
    print("pair-clause log-concavity", adjacent, separated, flush=True)


def verify_local_factors():
    """Prove the finite binomial-basis inequalities for a single clause."""
    from functools import lru_cache

    @lru_cache(None)
    def indices(total, count):
        if count == 1:
            return [(total,)]
        return [(a,) + b for a in range(total + 1)
                for b in indices(total - a, count - 1)]

    def difference(m, entries):
        j = m + len(entries)
        p = [comb(m, k) if k <= m else 0 for k in range(j + 2)]
        for ell in entries:
            star = [comb(ell, k) if k <= ell else 0 for k in range(j + 2)]
            star[1] += 1
            p = [sum(p[k - i] * star[i] for i in range(k + 1)) for k in range(j + 2)]
        gap = j * (p[j] - 1)**2 - (j + 1) * p[j - 1] * p[j + 1]
        return (1 + sum(entries)) * gap - p[j - 1] * (p[j] - 1)

    import math
    checked = 0
    for m in range(4):
        for d in range(1, 5):
            coefficients = {}
            for total in range(2 * (m + d) + 2):
                for a in indices(total, d):
                    if a != tuple(sorted(a)):
                        continue
                    value = difference(m, [v + 1 for v in a])
                    for b in product(*(range(v + 1) for v in a)):
                        if b != a:
                            weight = math.prod(comb(i, j) for i, j in zip(a, b))
                            value -= weight * coefficients[tuple(sorted(b))]
                    if value < 0:
                        raise AssertionError(("single-clause binomial coefficient", m, d, a))
                    coefficients[a] = value
                    checked += 1
    print("single-clause binomial coefficients", checked, flush=True)


def verify_three_clauses():
    """Check the finite remainder for three uncovered vertices.

    A pair of weak clauses shares either some free interior variables or one
    support with its leaves. The inclusion-exclusion checks use unsigned
    exact integer coefficients packed far enough apart to avoid any carry.
    """
    from functools import lru_cache
    from itertools import combinations

    hosts = 3
    limit = 22500  # Covers the two-clause residual bound 19900 with room to spare.
    max_leaves = 0
    while sum(comb(max_leaves, k) for k in range(min(3, max_leaves) + 1)) < limit:
        max_leaves += 1
    max_leaves -= 1
    bits = 4 * max_leaves + 18
    x = 1 << bits
    mask = x - 1
    star = [0] + [(1 + x)**ell + x for ell in range(1, max_leaves + 1)]

    shapes = []
    for left, right in ((0, 0), (0, 1), (1, 1)):
        direct = [[] for _ in range(hosts)]
        shared = []
        for i, subdivided in enumerate((left, right)):
            if subdivided:
                shared.append((i, i + 1))
            else:
                direct[i].append(i + 1)
                direct[i + 1].append(i)
        shapes.append((direct, shared))
    shapes.append(([[], [], []], [(0, 1, 2)]))

    def neighborhoods(direct):
        return [(1 << i) | sum(1 << j for j in neighbors)
                for i, neighbors in enumerate(direct)]

    pair_types = set()
    for direct, shared in shapes:
        closed = neighborhoods(direct)
        for i, j in combinations(range(hosts), 2):
            common_free = (closed[i] & closed[j]).bit_count()
            common_support = sum(i in group and j in group for group in shared)
            if common_free or common_support:
                sizes = sorted((closed[i].bit_count(), closed[j].bit_count()))
                pair_types.add((*sizes, common_free, common_support))

    @lru_cache(None)
    def weak_pools(free, shared_leaves):
        result = []

        def visit(start, total, count, p):
            j = free + count + bool(shared_leaves)
            if sum(comb(total, i) for i in range(min(total, j) + 1)) >= limit:
                return
            local = (1 + x)**free * p * (star[shared_leaves] if shared_leaves else 1)
            if ((local >> (bits * j)) & mask) >= limit:
                return
            if j >= 3:
                result.append((p, count))
            for ell in range(start, max_leaves - total + 1):
                visit(ell, total + ell, count + 1, p * star[ell])

        visit(1, shared_leaves, 0, 1)
        return result

    def check(p, poisson, data):
        before, middle = 1, (p >> bits) & mask
        p >>= 2 * bits
        k = 1
        while p:
            following = p & mask
            left, right = middle**2, before * following
            if poisson:
                left *= k
                right *= k + 1
            if left < right:
                raise AssertionError(("three-clause certificate", data, k, before, middle, following))
            before, middle = middle, following
            p >>= bits
            k += 1

    for m, n, overlap, common_support in sorted(pair_types):
        count = 0
        for ell in (range(1, max_leaves + 1) if common_support else (0,)):
            left, right = weak_pools(m, ell), weak_pools(n, ell)
            total_free = m + n - overlap
            base = (1 + x)**total_free * (star[ell] if ell else 1)
            left_free = (1 + x)**(total_free - m)
            right_free = (1 + x)**(total_free - n)
            for i, (p, d) in enumerate(left):
                for q, e in right[i if m == n else 0:]:
                    bad_left = (left_free * q) << (bits * (m + d + common_support))
                    bad_right = (right_free * p) << (bits * (n + e + common_support))
                    both = 1 << (bits * (total_free + d + e + common_support))
                    poly = base * p * q - bad_left - bad_right + both
                    check(poly, True, (m, n, overlap, common_support, ell, p, q))
                    count += 1
        print("weak pair", m, n, overlap, common_support, count, flush=True)

    @lru_cache(None)
    def small_pools(budget, minimum):
        result = []

        def visit(start, total, count, p):
            if count >= minimum:
                result.append((count, p))
            for ell in range(start, budget - total + 1):
                visit(ell, total + ell, count + 1, p * star[ell])

        visit(1, 0, 0, 1)
        return result

    for direct, shared in shapes:
        closed = neighborhoods(direct)
        count = 0
        for sizes in product(range(1, 6), repeat=len(shared)):
            budgets = [5 - sum(s for s, group in zip(sizes, shared) if i in group)
                       for i in range(hosts)]
            if min(budgets) < 0:
                continue
            factors = []
            for bad in range(1 << hosts):
                forced = 0
                for i in range(hosts):
                    if bad >> i & 1:
                        forced |= closed[i]
                h = forced.bit_count()
                value = x**h * (1 + x)**(hosts - h)
                for ell, group in zip(sizes, shared):
                    value *= x if any(bad >> i & 1 for i in group) else star[ell]
                factors.append(-value if bad.bit_count() & 1 else value)
            pools = [small_pools(budgets[i],
                                 max(0, 2 - len(direct[i]) - sum(i in group for group in shared)))
                     for i in range(hosts)]
            for choice in product(*pools):
                poly = 0
                for bad, term in enumerate(factors):
                    for i, (d, p) in enumerate(choice):
                        term *= x**d if bad >> i & 1 else p
                    poly += term
                check(poly, True, (direct, shared, sizes, choice))
                count += 1
        print("small triples", direct, shared, count, flush=True)


def refined_cherry_certificate(packed, base_terms, hosts, n_base, totals):
    """Verify unresolved cherry allocations by the hosts receiving a further cherry.

    With all active hosts exempt, the upper polynomial is independent of the
    allocation. The union bound for a failed host keeps its entire actual
    polynomial, including the forced states of already assigned cherries.
    """
    star = (1 + packed.base)**2 + packed.base
    full = (1 << hosts) - 1
    pow_star = [1]
    for _ in range(max(totals)):
        pow_star.append(pow_star[-1] * star)
    classes = 0

    def visit(terms, active, n, wanted):
        nonlocal classes
        classes += 1
        sums = terms.copy()
        for i in range(hosts):
            for mask in range(full + 1):
                if mask >> i & 1:
                    sums[mask] += sums[mask ^ (1 << i)]
        actual = sums[full]
        if 0 in wanted and not packed.unimodal(actual, n):
            raise AssertionError(("refined cherry base", n, active))
        remaining = [k for k in wanted if k]
        if not remaining:
            return
        ceiling = sums[full ^ active]
        if active.bit_count() == 1:
            for k in remaining:
                p = pow_star[k] * ceiling + ((actual - ceiling) << (k * packed.bits))
                if not packed.unimodal(p, n + 3 * k):
                    raise AssertionError(("one active cherry host", n, active, k))
            return
        error = sum(ceiling - sums[(full ^ active) | (1 << i)]
                    for i in range(hosts) if active >> i & 1)
        first = ceiling - (ceiling << packed.bits)
        lower = first - error
        upper = first + (error << packed.bits)
        second = first - (first << packed.bits) + (2 * error << packed.bits)
        bad = [k for k in remaining
               if not packed.certified([pow_star[k] * v for v in (lower, upper, second)], n + 3 * k)]
        if not bad:
            return
        subset = active
        while subset:
            size = subset.bit_count()
            next_wanted = [k - size for k in bad if k >= size]
            if next_wanted:
                following = []
                for mask, value in enumerate(terms):
                    omitted = (mask & subset).bit_count()
                    factor = pow_star[size - omitted] << (packed.bits * omitted)
                    following.append(value * factor)
                visit(following, subset, n + 3 * size, next_wanted)
            subset = (subset - 1) & active

    visit(base_terms, full, n_base, totals)
    return classes


def connected_host_shapes(max_hosts):
    """Generate unrooted incidence trees, including shared supports of arbitrary degree."""
    def multisets(weighted_types, total):
        def visit(start, remaining, chosen):
            if not remaining:
                yield tuple(chosen)
                return
            for i in range(start, len(weighted_types)):
                size, value = weighted_types[i]
                if size > remaining:
                    break
                chosen.append(value)
                yield from visit(i, remaining - size, chosen)
                chosen.pop()
        return visit(0, total, [])

    rooted = {1: [()]}
    branches = []
    result = []
    for size in range(1, max_hosts + 1):
        if size > 1:
            rooted[size] = list(multisets(branches, size - 1))
        hosts = sorted((i, p) for i in range(1, size + 1) for p in rooted[i])
        # A direct edge leads to one host. A shared support leads to
        # a nonempty forest of child hosts, in addition to its parent.
        branches.extend(sorted((size, (0, (tree,))) for tree in rooted[size]))
        branches.extend(sorted((size, (1, forest)) for forest in multisets(hosts, size)))
        if size < 4:
            continue
        seen = set()
        for tree in rooted[size]:
            neighbors, colors = [], []

            def build(node, color, parent):
                v = len(neighbors)
                neighbors.append([])
                colors.append(color)
                if parent >= 0:
                    neighbors[parent].append(v)
                    neighbors[v].append(parent)
                if color:
                    for child in node:
                        build(child, 0, v)
                else:
                    for kind, children in node:
                        if kind:
                            build(children, 1, v)
                        else:
                            build(children[0], 0, v)

            build(tree, 0, -1)
            key = colored_signature(neighbors, colors, [i for i, c in enumerate(colors) if not c])
            if key not in seen:
                seen.add(key)
                result.append((size, neighbors, colors))
    return result


def colored_signature(neighbors, labels, roots):
    def rooted(v, parent):
        return labels[v], tuple(sorted(rooted(w, v) for w in neighbors[v] if w != parent))
    return min(rooted(v, -1) for v in roots)


def connected_defect_rows(rmax, shapes):
    """Use the small-component theorems and enumerate the sole remaining component."""
    from collections import Counter
    from functools import lru_cache

    final_cherries = largest_cherry_case(rmax)
    nmax = 3 * final_cherries + 4 * rmax + 4
    pack = Packed(nmax + 5, nmax + 3)
    y = pack.base
    star = [(1 + y)**ell + y for ell in range(rmax + 4)]
    kernel = (1 + y)**2

    def choices(budget):
        yield 2, 0
        if budget:
            yield 1, 1
        for cost in range(1, budget + 1):
            yield cost + 2, cost

    @lru_cache(None)
    def private_pools(budget):
        types = [(cost, ell) for ell, cost in choices(budget) if cost]
        pools = []

        def visit(start, cost, parts):
            pools.append((cost, tuple(parts)))
            for i in range(start, len(types)):
                weight, ell = types[i]
                if cost + weight <= budget:
                    visit(i, cost + weight, parts + [ell])
        visit(0, 0, [])
        return pools

    stats = Counter()
    for hosts_count, neighbors, colors in shapes:
        hosts = [i for i, c in enumerate(colors) if not c]
        shared = [i for i, c in enumerate(colors) if c]
        nodes = shared + hosts
        labels = [None] * len(nodes)
        host_bit = {v: 1 << j for j, v in enumerate(hosts)}
        closed = [host_bit[v] | sum(host_bit[w] for w in neighbors[v] if not colors[w])
                  for v in hosts]
        shared_masks = [sum(host_bit[w] for w in neighbors[v]) for v in shared]
        full = (1 << hosts_count) - 1
        seen = set()

        def certify_budget(remaining):
            key = colored_signature(neighbors, labels, hosts)
            if key in seen:
                return
            seen.add(key)
            stats["profiles"] += 1
            limit = largest_cherry_case(rmax - remaining)
            pools = [labels[v][1] for v in hosts]
            shared_leaves = [labels[v][1] for v in shared]
            mandatory = [max(0, 2 - len(neighbors[v]) - len(pool)) for v, pool in zip(hosts, pools)]
            initial = shared_leaves.count(2) + sum(mandatory)
            if initial > limit:
                return
            base_n = (hosts_count + sum(1 + ell for pool in pools for ell in pool) +
                      sum(1 + ell for ell in shared_leaves) + 3 * sum(mandatory))
            terms = []
            for bad in range(full + 1):
                forced = 0
                for i, mask in enumerate(closed):
                    if bad >> i & 1:
                        forced |= mask
                h = forced.bit_count()
                term = y**h * (1 + y)**(hosts_count - h)
                for mask, ell in zip(shared_masks, shared_leaves):
                    term *= y if bad & mask else star[ell]
                for i, pool in enumerate(pools):
                    if bad >> i & 1:
                        term *= y**(len(pool) + mandatory[i])
                    else:
                        term *= star[2]**mandatory[i]
                        for ell in pool:
                            term *= star[ell]
                terms.append(-term if bad.bit_count() & 1 else term)

            sums = terms.copy()
            for i in range(hosts_count):
                for mask in range(full + 1):
                    if mask >> i & 1:
                        sums[mask] += sums[mask ^ (1 << i)]
            rows = []
            for exempt in range(full + 1):
                p = sums[full ^ exempt]
                first = p - (p << pack.bits)
                rows.append((first, first, first - (first << pack.bits)))
            failed_totals = []
            for extra in range(limit - initial + 1):
                n = base_n + 3 * extra
                if extra:
                    multiplied = [tuple(a * kernel for a in row) for row in rows]
                    next_rows = []
                    for exempt, old in enumerate(rows):
                        branch = list(multiplied[exempt | 1])
                        for i in range(1, hosts_count):
                            other = multiplied[exempt | (1 << i)]
                            branch = [pack.extreme(a, b, n + 2, j != 0)
                                      for j, (a, b) in enumerate(zip(branch, other))]
                        next_rows.append(tuple(a + (b << pack.bits) for a, b in zip(branch, old)))
                    rows = next_rows
                stats["rows"] += 1
                stats["allocations"] += comb(extra + hosts_count - 1, hosts_count - 1)
                if pack.certified(rows[0], n):
                    continue
                failed_totals.append(extra)
            if failed_totals:
                stats["refined panels"] += len(failed_totals)
                stats["refined classes"] += refined_cherry_certificate(
                    pack, terms, hosts_count, base_n, failed_totals
                )

        def visit(i, budget):
            if i == len(nodes):
                certify_budget(budget)
                return
            node = nodes[i]
            if colors[node]:
                for ell, cost in choices(budget):
                    labels[node] = (1, ell)
                    visit(i + 1, budget - cost)
            else:
                for cost, parts in private_pools(budget):
                    labels[node] = (0, parts)
                    visit(i + 1, budget - cost)
        visit(0, rmax - 2 * hosts_count)
    return stats


def connected_shard(args):
    budget, shape = args
    return connected_defect_rows(budget, [shape])


def verify_connected_defects(rmax, jobs):
    from collections import Counter
    from multiprocessing import Pool

    shapes = connected_host_shapes(rmax // 2)
    stats = Counter()
    if jobs <= 1:
        stats = connected_defect_rows(rmax, shapes)
    else:
        with Pool(jobs) as workers:
            for row in workers.imap_unordered(connected_shard, ((rmax, shape) for shape in shapes)):
                stats.update(row)
    print("connected defect certificates", rmax, "shapes", len(shapes), stats, flush=True)


def verify_obstruction_variance():
    """Check the conditional center variance on every possible return rank of the 31-vertex tree."""
    from collections import Counter
    from fractions import Fraction
    from functools import reduce
    from itertools import product as choices

    def unit(holes, free):
        return Counter({(holes, free): 1})

    def multiply(a, b):
        result = Counter()
        for (h, f), x in a.items():
            for (j, e), y in b.items():
                result[h + j, f + e] += x * y
        return result

    def cube(a):
        return reduce(multiply, [a] * 3, unit(0, 0))

    counts = Counter()
    for root in (0, 1):
        branches = []
        for hub in (0, 1):
            arms = [Counter(), Counter()]
            for head, support in choices((0, 1), repeat=2):
                if head or support or hub:
                    arms[head].update(unit(2 - head - support, support))
            valid = cube(arms[0] + arms[1])
            if not (root or hub):
                valid -= cube(arms[0])
            branches.append(multiply(unit(1 - hub, 0), valid))
        tree = cube(branches[0] + branches[1])
        if not root:
            tree -= cube(branches[0])
        counts.update(multiply(unit(1 - root, 0), tree))

    for k in range(7, 16):
        states = [(Fraction(c * comb(f + 2, k - h), (f + 2) * (f + 1)), 2 * h + f, f)
                  for (h, f), c in counts.items() if 0 <= k - h <= f + 2]
        total = sum(w for w, _, _ in states)
        center = sum(w * c for w, c, f in states) / total
        leaves = sum(w * f for w, c, f in states) / total
        variance = sum(w * (c - center)**2 for w, c, f in states) / total
        covariance = sum(w * (c - center) * (f - leaves) for w, c, f in states) / total
        assert 1000 * (leaves + 2 - variance - abs(covariance)) > 1999
        assert leaves + 1 - abs(center + 2 - 2 * k) > 3


def verify_repeated_branches():
    """Check both all-order lines through the 31-vertex obstruction."""
    from fractions import Fraction

    def multiply(a, short):
        result = [0] * (len(a) + len(short) - 1)
        for j, c in enumerate(short):
            if not c:
                continue
            end = j + len(a)
            if c == 1:
                result[j:end] = [x + y for x, y in zip(result[j:end], a)]
            else:
                result[j:end] = [x + c * y for x, y in zip(result[j:end], a)]
        return result

    def check_unimodality(a, parameters):
        fell = False
        for left, right in zip(a, a[1:]):
            if fell and right > left:
                raise AssertionError(("repeated branches", parameters, left, right))
            if right < left:
                fell = True

    H = [1, 10, 42, 93, 111, 66, 17, 1]
    D = [1, 10, 42, 93, 110, 63, 14]
    E = [0, 1, 9, 30, 44, 27, 6]
    for p in (H, D):
        for k in range(6):
            assert 3 * (k + 1) * p[k + 1] >= 4 * (6 - k) * p[k]
    for k in range(1, len(H) - 1):
        assert k * H[k]**2 >= (k + 1) * H[k - 1] * H[k + 1]
    for k in range(1, len(D) - 1):
        assert D[k]**2 >= D[k - 1] * D[k + 1]
    assert all(7 * a <= 3 * b for a, b in zip(E, D))
    h = d = e = [1]
    checked = 0
    for t in range(1, 1000):
        h, d, e = multiply(h, H), multiply(d, D), multiply(e, E)
        if 24 <= t <= 47:
            for j, value in enumerate(d):
                factor = Fraction(987, 1000)**(3 * t) * Fraction(51, 50)**(10 * t - 3 * j)
                if Fraction(value, h[j])**3 > factor:
                    raise AssertionError(("hub comparison", t, j))
                checked += 1
        poly = [v + (d[i - 1] - e[i - 1] if 0 < i <= len(d) else 0) for i, v in enumerate(h)]
        check_unimodality(poly, (t, 3))
        if t == 3:
            assert [poly[31 - k] for k in (10, 11, 12)] == [1, 51, 3593]
    assert 100 * 1000 * 987**1000 <= 1000**1000

    G, F, B = [1, 3, 2], [1, 3, 1], [0, 1, 1]
    types = [(G, G, G), (G, G, F), (G, G, B), (G, F, F), (G, F, B), (G, B, B), (F, F, F)]
    kernels = [multiply(multiply(a, b), c) for a, b, c in types]
    for k, (a, b) in enumerate(zip(*kernels[:2])):
        assert Fraction(b, a) <= Fraction(33, 32)**(1 - k)
    factors = (
        ((0, 1), (1, 1)), ((1, 3), (2, 3)), ((2, -3),),
        ((2, 3), (3, 3)), ((3, -6),), ((3, 3),), ((3, 1),),
    )
    powers = [[1] for _ in types]
    for m in range(1, 500):
        powers = [multiply(old, kernel) for old, kernel in zip(powers, kernels)]
        poly = [0] * (6 * m + 4)
        for p, group in zip(powers, factors):
            for shift, weight in group:
                end = shift + len(p)
                poly[shift:end] = [a + weight * b for a, b in zip(poly[shift:end], p)]
        check_unimodality(poly, (3, m))
    assert 60000 * 500 * 32**625 <= 33**625
    print("hub multiplicities", 999, "contraction entries", checked, "arm multiplicities", 499, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (omit -O).")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--repeated-branches", action="store_true",
                       help="verify both all-order multiplicity families")
    group.add_argument("--connected-defects", type=int, choices=(10, 11, 12),
                       help="use the connected incidence reduction through the given budget")
    parser.add_argument("--jobs", type=int, default=1, help="workers for the connected incidence calculation")
    group.add_argument("--proof", action="store_true", help="print the accompanying mathematical proof")
    group.add_argument("--three-clauses", action="store_true",
                       help="verify the structural certificates for up to three uncovered vertices")
    group.add_argument("--pair-clauses", action="store_true",
                       help="check interactions of two uncovered vertices")
    group.add_argument("--leaves", type=int, choices=sorted(SHAPES))
    group.add_argument("--defects", type=int, choices=range(4, 11),
                       help="verify the remaining incidence profiles through a given defect budget")
    parser.add_argument("--shape", type=int, help="run one shape, numbered from one in SHAPES")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.repeated_branches:
        verify_obstruction_variance()
        verify_repeated_branches()
    elif args.connected_defects is not None:
        verify_connected_defects(args.connected_defects, args.jobs)
    elif args.proof:
        print(PROOF)
    elif args.three_clauses:
        verify_local_factors()
        verify_three_clauses()
    elif args.pair_clauses:
        verify_local_factors()
        if args.shape is not None:
            parser.error("--shape requires a leaf-count calculation")
        verify_two_clauses()
    elif args.defects is not None:
        if args.shape is not None:
            parser.error("--shape requires a leaf-count calculation")
        verify_defects(args.defects)
    else:
        verify(args.leaves or 4, args.shape)
