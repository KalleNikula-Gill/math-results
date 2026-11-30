# Gallot–Moree–Wilms Question 53: exact eventual height tables

**Theorem.** The entire proposed eventual table is correct. For all
prime q>2p²(p−1)², with p=13,17,19,23, the greatest coefficient
height M(p;q) of Φ_{pqr} as r ranges over primes greater than q
is the following, indexed by q mod p=1,…,p−1.

| p | Heights in residue order | Sufficient strict lower bound on q |
|---|---|---|
| 13 | 7,7,7,8,8,7,7,8,8,7,7,7 | 48,672 |
| 17 | 9,9,9,10,10,9,10,9,9,10,9,10,10,9,9,9 | 147,968 |
| 19 | 10,10,10,12,11,9,11,11,10,10,11,11,9,11,12,10,10,10 | 233,928 |
| 23 | 12,12,12,14,14,11,13,11,14,13,12,12,13,14,11,13,11,14,14,12,12,12 | 512,072 |

This is an exact computer-assisted proof of a finite table, not a
search through bounded primes. The finite reduction and its explicit
stabilization bound hold for every odd prime p and nonzero q residue.
Only the displayed four rows are evaluated. This proof uses no
general stabilization result from the literature.

## 1. Exact coefficient formula

Let N=pq and let h be the inverse of q modulo p in {1,…,p−1}.
Define ρ by (ρ+1)p+hq=N+1. Each binary exponent 0≤i<N has
coordinates 0≤u<q, 0≤v<p, with i=[up+vq]_N, where brackets
denote the least nonnegative residue. Its binary coefficient
b(u,v) is +1 if u≤ρ and v<h, −1 if u>ρ and v≥h, and 0
otherwise. In the first case i=up+vq; in the second
i=up+vq−N. This follows by taking those two geometric rectangles
with signs and multiplying their difference by
(1−X^p)(1−X^q); the product is (1−X)(1−X^N).

For prime r>q let t=[r^(−1)]_N and U=[tK]_N at coefficient
exponent K, and set a=[t]_p, w=[p^(−1)t]_q, T=floor(K/r).
Write (u₀,v₀) for the coordinates of U. For 0≤m<p and
η=0,1 the contribution to [X^K]Φ_{pqr} is
```
(−1)^η b(u_m,v_{mη}) if [u_m p+v_{mη} q]_N≤T, else 0,
u_m=[u₀−wm]_q,  v_{mη}=[v₀−h a m−η a]_p.          (1)
```
To see this, Φ_{pqr}(X)=Φ_{pq}(X^r)/Φ_{pq}(X), and the
reciprocal binary polynomial has the formal expansion
(Σ_{m=0}^{p−1}(X^m−X^{m+q})) Σ_{j≥0}X^{jN}.
For the summand indexed by m,η, the only possible binary
exponent is i=[t(K−m−ηq)]_N, and ri≤K is exactly the cutoff.
Indeed, if ri≤K then K−ri is nonnegative and has canonical
residue m+ηq, so it is at least m+ηq.

Conversely, take any 1≤a<p, 1≤w<q, canonical u₀,v₀ and
nonnegative integer T. The simultaneous congruences
t≡a (mod p), t≡pw (mod q) give a unit modulo N. By Dirichlet,
there are primes r>N with [r^(−1)]_N=t. Choose
`K=Tr+[r(U−T)]_N`, where U=[u₀p+v₀q]_N. This gives exactly
the chosen cutoff and coordinate data. Formula (1) applies for every
such K including beyond the degree, where the coefficient is zero.
Hence every nonzero ordered prefix sum of integer binary events
is realized by a genuine coefficient, by taking T to be the last
event's index.

## 2. A finite arrangement independent of q

Fix p and the residue class of q, hence h. Put β=1−h/p,
x=u₀/q, y=w/q, and z_m={x−m y}, where braces denote
fractional part. Then
```
u_m≤ρ  if and only if  z_m<β.
```
Indeed ρ+1=qβ+1/p is an integer, so an integer u_m
is at most ρ precisely when u_m<qβ. There is no approximation
of the binary boundary.

We can therefore build events for any real 0<x,y<1 away from
the following walls:
```
 x={m y}  and  x={m y+β},  for m=0,…,p−1.             (2)
```
With v=v_{mη} from (1), a positive binary event is permitted
when z_m<β and v<h, at normalized exponent e=z_m+v/p.
A negative binary event is permitted when z_m>β and v≥h,
at normalized exponent e=z_m+v/p−1. The contribution
weights are their respective signs times (−1)^η.
All active normalized exponents lie in [0,1). These formulas
are continuous inside each wall cell. In particular, an active
positive exponent could meet zero only at a wrap wall with v=0,
and an active negative exponent only at a support wall with v=h.
Events with zero coefficient are omitted.

Use the vertical breakpoints
```
Y={ j/(p d) : 1≤d≤p−1, 0≤j≤p d }.                     (3)
```
Between adjacent distinct Y values the horizontal order of all
walls (2), relative also to x=0,1, cannot change. A collision
of walls of different slopes m,m' forces
p(m−m')y to be an integer; walls of the same slope have
different offsets modulo one. Wraps of wall branches at 0 or 1
are collisions with the fixed wrap wall for m=0. Thus within
each vertical slab, the open cells bounded by consecutive x
walls each meet a fixed midpoint of that slab.

Inside any such cell, fix a and v₀. The active events and their
signs are constant. So is their relative order: an equality
between exponents from distinct m,m' again forces p(m−m')y
to be an integer, since x cancels and the other terms are
integers or multiples of 1/p. The two events from a single m
have distinct v because a is nonzero, so they cannot tie either.
Therefore the absolute prefix maximum after sorting events
is constant throughout a cell.

For actual prime q>p, the value y=w/q has reduced denominator
q and cannot equal a breakpoint (3). A support wall
z_m=β is similarly impossible. The remaining wall cases have
z_m=0 and are faithfully sampled by moving x slightly to
the right: zero belongs to the low u block, its event has
the appropriate limiting exponent, and distinct event
exponents cannot tie at the actual y. This also handles x=0.
Consequently the maximum over the finite arrangement bounds
M(p;q) above for every prime q>p, even before stabilization.

## 3. Explicit stabilization for prime q

Choose y as the arithmetic midpoint of the adjacent Y fractions,
with denominators p d, p d'. It can be represented in denominator
D=2p d d'≤2p(p−1)². At this y every x wall has denominator
dividing D. Choose x at the midpoint of consecutive x-wall
positions, including x=0 and 1 as endpoints. Its distance
from all x-wall positions is at least 1/(2D). The distance of
y from the bounding vertical breakpoints is also at least
1/(2p d d')≥1/(2p(p−1)²).

Round x and y independently to nearest multiples of 1/q.
Each coordinate moves by at most 1/(2q). For
q>2p²(p−1)² these points stay in the same vertical slab and
within 0<x,y<1. Since each wall is affine there with slope
at most p−1 in absolute value, its signed x-clearance changes
by at most p/(2q)<1/(4p(p−1)²)≤1/(2D). This stays in
the same open cell. For prime q the rounded nonzero slope
numerator w is a unit, so (1) realizes the entire ordered
prefix list. Thus every finite arrangement maximum equals
M(p;q) for all such primes in its chosen residue class.

## 4. Exact finite calculation

The following pseudocode exhausts the arrangement. It depends
only on small integers p and h. Use integer arithmetic by
representing the midpoint y as n/D with D=2p d d'. All x-wall
positions are integral multiples of 1/D; represent the x
midpoint and all event exponents in units of 1/(2D).
```
for h in 1,...,p−1 (for q residue h⁻¹ modulo p):
  best = 0
  for each consecutive pair left,right in sorted(unique(Y)):
    y = (left+right)/2
    walls = sorted(unique({0,1} union the two sets in (2)))
    for each consecutive pair lower,upper in walls:
      x = (lower+upper)/2
      for a=1,...,p−1 and v₀=0,...,p−1:
        events = empty list
        for m=0,...,p−1 and η=0,1:
          compute z_m, v_{mη}
          if z_m<β and v_{mη}<h:
            add exponent z_m+v_{mη}/p with weight (−1)^η
          else if z_m>β and v_{mη}≥h:
            add exponent z_m+v_{mη}/p−1 with weight −(−1)^η
        sort events by exponent
        update best with every absolute prefix sum of the weights
```
The executable `reference.cpp` implements this direct
calculation, omitting a sort only where the total number of positive
and negative events already proves that a tuple cannot exceed the
target (or cannot be needed to reach it). It scans all a, with no
residue or sign symmetry used. Output records attainment as well
as the nonexceedance check for each row entry. Compile and run:
```
g++ -O3 -std=c++17 reference.cpp -o reference
./reference
```
Independently, `arrange.cpp` computes the maxima without
using any table as input, by sorting a cyclic order of all
potential exponents before determining active ones via bit masks.
Its output files `p13.log`, `p17.log`, `p19.log`, and `p23.log`
give a rational interior maximizing pair (x,y) and associated
a,v₀, cutoff, and signed prefix for all 68 entries.
These exact finite evaluations give the table above.

## 5. Smaller, witness-specific sufficient cutoffs

The general bound in §3 preserves every cell, but to establish
the lower bound only one maximizing cell per residue is needed.
The archived witnesses give improved sufficient strict lower
bounds on q: 3,718, 8,670, 12,274, and 22,218, respectively.
To verify these, for each recorded (x,y) let δ_y be the distance
to (3). The condition q>1/(2δ_y) preserves the vertical slab.
For an x-wall with slope m and distance δ_x at the witness,
q>(m+1)/(2δ_x) preserves its side; also apply this with m=0
to the endpoints 0 and 1. The maximum of these finitely many
positive rational thresholds is enough for that witness.
The exact implementation `witness_cutoffs.py` takes its floor
(since q is an integer and the comparison is strict), then reports
the largest over all residues at each p. Results are in
`witness_cutoffs.log`.
