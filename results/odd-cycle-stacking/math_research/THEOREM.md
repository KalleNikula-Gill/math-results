# Stacking on every odd cycle

A move on an undirected graph removes two pebbles from one vertex and puts one on a neighbor. A configuration stacks if a finite sequence leaves all surviving pebbles on one vertex. The stacking number is the least t≥2 for which every configuration of exactly t pebbles stacks.

**Computer-assisted theorem.** For the odd cycle C_(2n+1):
- n=1: stack(C3)=4;
- n=2: stack(C5)=8;
- every n≥3: stack(C_(2n+1))=5·2^(n−1)−3.

**Proof map.**
1. lower_bound.md and odd_cert.py give an all-n local-induction certificate: the pile 5·2^(n−1)−6 at 0, plus one at each of n−1,n+1, does not stack.
2. almost_upper.md proves the sharp bound for one arbitrary purse and any singleton exterior via explicit gathering recipes. adjacent_upper.md, adjacent_check.py, improve_slack.py and cutoff.md extend this to two adjacent purses with the one-third smaller-purse bonus used below.
3. asymptotic.md gives the charge-preserving simulation of a virtual adjacent pair by a general interval using endpoint price separation and an integral flow whose moves can be scheduled. eventual_exact.md proves eventual exactness by a quantitative concentration argument; cutoff.md sharpens its explicit infinite range to n≥21. Additional reserve, geometric-dominance and cap refinements are spelled out in finite_prices.md and geometric.md.
4. For n=12,…,20, finite_prices.md supplies a finite rational linear infeasibility proof over all short-defect price profiles. cycle_recognition.md proves the fractional double-cover criterion and the pricing characterization needed to enumerate those profiles; it also gives a separate polynomial-time exact recognizer for binary-input stacks on *any* cycle. For n=10,11, geometric.md strengthens the finite inequalities using the product of two exponential moments.
5. For n=9, cap_window.md uses an exact absorbing-cap recurrence and signed price constraints. For n=7,8, final_boxes.md closes all integer boxes, with a direct independent all-price run that does not use an SMT prefilter. The configuration classes are not sampled; every residual bin is completely covered.
6. A second complete all-price box replay, independent of the QF linear price filter, verifies all of n=6,7,8,9 in 26 bins apiece; it is the default short route in replay.py. C3,C5,C7,C9,C11 and C13 were also checked by the direct reverse enumeration from smaller failing totals (see losers.cpp for small checks, loserfast.cpp and fast13.txt for the last). The terminal C13 layers have exactly one bad dihedral orbit at size 156, and none at 157. For n=1..5 use the corresponding small direct values (4,8,17,37,77).
7. The universal success at S and the lower obstruction imply the *first* all-stacking size is S: sizes ≥N+1 can always fall by one legal move, and smaller sizes have the frozen singleton counterexamples in lower_bound.md.

These research notes form a computer-assisted argument with replayable source, not a claim of peer review. Some component notes were written when only a special case or asymptotic was known and retain historical scope statements; the theorem here uses their individually stated lemmas together with the later certified finite closures.
