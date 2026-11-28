# Order-23 sign-matrix determinant verification

A sign matrix attaining the stated lower bound is in [order23_witness.py](order23_witness.py). No claim is made that it attains the unrestricted maximum.

Put T = 662671875. The code checks upper bounds and necessary conditions for
a sign matrix M to satisfy |det M| >= 2^22 T. It uses integer arithmetic for
every decision. The unrestricted equality at T remains unresolved.

## Reproducing the calculations

Use Python 3.10 or later. The two C++17 programs use a compiler with
128-bit integer support, such as GCC or Clang, and the GMP C++ interface.

```sh
python3 verify_order23.py
c++ -std=c++17 -O3 verify_two_vertices.cpp -lgmpxx -lgmp -o verify_two_vertices
c++ -std=c++17 -O3 verify_high_band.cpp -lgmpxx -lgmp -o verify_high_band
python3 verify_order23.py --two ./verify_two_vertices
python3 verify_order23.py --high ./verify_high_band 690000000
```

The first command verifies the exact conditional maxima and the one-vertex
deletion result. The other commands verify the two-vertex deletion result and
the upper bound. The high-band search is the longest computation.
All checks run offline.

## Conditional determinant maxima

Switch each row of M to give it an even number of minus signs. Then all
entries of its Gram matrix G are congruent to 3 modulo 4. Let B_m be the
maximum determinant of a symmetric positive definite integer matrix of order m, diagonal
23, with these congruences. We also maximize with a specified principal block
K. In the following argument, a free vertex is one outside K.

Suppose the conditional maximum exceeds 20 times an upper bound for the
determinant obtained by deleting any free vertex. In a maximizing completion
every free vertex has final Schur complement greater than 20. For two free
vertices delete them both, giving a matrix C. If their columns into C are
b,c, put u=b' C^-1 b, v=c' C^-1 c, w=b' C^-1 c. Here the prime denotes
transpose. Conditioning on fewer vertices can only increase a Schur
complement, so u,v<3 and |w|<=sqrt(uv)<3. For a mutual entry a the determinant
divided by det C is

    (23-u)(23-v) - (a-w)^2.

Any maximizing free-free entry belongs to {-1,3}, since an entry outside that
pair can be moved strictly closer to w. For a=3,

    (3-w)^2 >= (3-sqrt(uv))^2 >= (3-u)(3-v).

Thus the displayed determinant ratio is at most 20(26-u-v). Copying the
connections of the vertex with the smaller value of u,v to the other vertex,
keeping their mutual entry 3, gives 20(26-2 min(u,v)). The gain is strict
unless u=v and b=c, as follows from the equality conditions. The replacement
is positive definite by its two-dimensional Schur complement. Consequently
the free vertices form cliques of 3-entries, different cliques are linked
by -1, and every vertex in a clique has the same vector of entries into K.

For free clique sizes b_i, write L=lcm(5+b_i), h_i=L/(5+b_i),
beta_i=b_i h_i, R=4L-sum(beta_i). Their matrix is

    D = 20 I + 4 diag(J_{b_i}) - J,

and det(D)=4^(m-1) 5^(m-k) prod(5+b_i) R/L, where m=sum b_i and k is the
number of cliques. Induction over m=1,...,23 proves the unrestricted formula
B_m=max det(D) using the strict inequality max det(D)>20 B_{m-1} at every
step. The code verifies each strict comparison. In particular the optimal
partitions at m=21,22,23 are (3,3,3,3,3,3,3), (3,3,4,4,4,4), and
(3,4,4,4,4,4), respectively.

If K has order r and the free cliques have cross vectors v_i, each satisfies
v_i' K^-1 v_i < 3. Its coordinates must come from {-5,-1,3,7}, since
v_ij^2 <= K_jj v_i' K^-1 v_i < 69. Enumerate the partitions and these
vectors, identifying permutations of equal-sized cliques. Put

    S = sum beta_i v_i v_i',    U = sum beta_i v_i.

A rank-one inversion of D and a Schur complement give

    det G = det D / ((4L)^r R) * det [[4LK-S, -U], [-U', R]].

For the pruning bound let X be the whole matrix of cross entries, with one
row for each free vertex. The trace of K^-1 X' D^-1 X is

    (trace(adj(K) S) + U' adj(K) U / R) / (4L det K).

The ratio det G/(det D det K) is bounded above by (1-trace/r)^r, by AM-GM
on the eigenvalues of I-K^(-1/2) X' D^-1 X K^(-1/2). The search first omits
the nonnegative U term to bound the choices, then includes it at a leaf.
The code rounds in the direction that retains all possible maximizers.

For each pinned exceptional pair, the induction compares the typed-clique
maximum with 20 times the previous conditional maximum and verifies the
strict comparison for every order. For the pinned triple (3,3,-1) the computed winner
exceeds 20 B_22, so the unconditional deletion bound suffices. All winning
matrices have their determinants and positive definiteness checked directly.
The maxima of det G/4^22 for the exceptional values -21,-17,-13,-9,-5,7,11,15,19,
respectively, are

    42057037353515625    197815704345703125   324103546142578125
    418625000000000000   479110748291015625   474490722656250000
    408393951416015625   307279907226562500   171148590087890625.

For the triple the maximum is 502166381835937500. In particular every
threshold sign Gram has all off-diagonal entries in {-5,-1,3,7}.

## Exclusion after deleting one or two vertices

Enumerate a partition of the free vertices and the multiset of their
connections into the distinguished block K separately for each clique. The
connections within a clique can vary. The distinguished pair, when there is
one, is ordered. An orbit for one distinguished pair may represent the same
underlying Gram as an orbit for another pair.

For one distinguished vertex the formula and integer bounds are in
bordered_candidates(). For two, let z_a be the two-dimensional vector at
free vertex a, let W_i be the sum in clique i, and use the L,h_i,R above. Put

    S = L sum_a z_a z_a' - sum_i h_i W_i W_i',
    U = sum_i h_i W_i.

Then det G = det D times det(20LR K - R S - 5UU') / (20LR)^2. AM-GM bounds
the trace by the same method as above. Within a clique,
W_i W_i' <= b_i sum_{a in i} z_a z_a' in positive semidefinite order, which
gives the inexpensive profile lower bound used in the enumeration. The
additional bound z_a' K^-1 z_a <= 23 - (2^22 T)^2/B_22 follows from deleting
vertex a. Trial division and integer square roots determine precisely which
determinants can be squares of multiples of 2^22.

For the column check form bins from the vertices in each free clique having
identical connections into K, and singleton bins for its distinguished vertices.
Let H be their indicator matrix, E=H' G H, S0=H' H. On the space
orthogonal to H, G acts as 20 I. For a sign column x, its vector of bin sums
t=H' x therefore satisfies

    3 + t' (20 E^-1 - S0^-1) t = 0.

This follows from x' G^-1 x=1. Also the sum of tt' over the columns equals E.
The code enumerates a superset of the possible t by reducing the quadratic
equation modulo 1000003. It rejects the matrix when E lies outside the
linear span of the tt' over F_101. All required modular inverses are checked
by elimination. Column signs may be switched to give +1 on a chosen singleton.

When this test passes, fix each possible first column y in turn, up to
permutations within bins. Split the bins by the signs of y. Any other column x
must satisfy

    20 y' G^-1 x = y' x + (H'y)' (20 E^-1 - S0^-1)(H'x) = 0.

In the refined bins the required moment matrix is H_new' (G-yy') H_new.
For every remaining candidate, the corresponding span test fails for every
choice of y. This argument only uses necessary conditions and therefore
also safely handles modular false positives.

With one distinguished vertex there are 632 square cases and three survive
the first test. For distinguished pair values -5,-1,3,7, the counts are,
respectively, 1236,20731,10296,153. The first test leaves 4,26,14,0.
The refined test leaves zero in every class.

## Exhaustive upper-band search

Let B be the desired lower cutoff for det G itself. At B>20 B_22, every
vertex in every retained Gram has final Schur complement greater than 20.
In a simple Gram (off-diagonals -1,3), if the 3-edge graph is not a union of
cliques there is an adjacent pair with distinct closed neighborhoods. The
copying inequality above gives a strict determinant increase by making the
two vertices true twins. Repetition must reach a union of cliques because
the class is finite. This proves completeness of the reverse search.

The program starts from every clique partition above B. For each graph found,
delete a member of an adjacent twin pair, and try all ways to adjoin a vertex
to the resulting 22-vertex graph. For a twin class of size s it suffices to
try each possible number h=0,...,s of neighbors. Any extra graphs reached
by allowing all neighborhoods still meet the cutoff. A canonical graph key
encodes the weighted twin quotient component by component using partition
refinement and individualization. A terminal key records every quotient
weight and adjacency, so equal keys represent isomorphic graphs.

If D is the deletion matrix, A=adj(D), and w=-1+4 times the indicator of
the selected neighbors, the new normalized determinant is
(23 det D - w' A w)/4^22. This is an integer quadratic in the neighbor counts.
The code evaluates it using its exact constant, linear, and pair coefficients.
The optional lower bound on w' D^-1 w is additive across twin classes. For
a class of size s, common degree d and h neighbors, its contribution is

    4 h(s-h)/(5s) + (4h-s)^2/(s(24+4d)).

The first term is the exact contribution of the contrast within the class.
For class constants, D <= diag(24+4d) follows from D=24I+4A_graph-J and
positivity of the graph Laplacian. The program rounds each contribution down.

For lower cutoffs the program also considers one exceptional entry. With the
notation u,v,w above put d0=det G/det C and a=G_ij. Since
|w|<=sqrt(uv)<23 and x^2-46x decreases for 0<=x<23,

    d0 <= 529-a^2-46|w|+2aw.

For a=-5 this gives w>=(d0-504)/36. Changing a to -1 increases d0 by
24+8w, so the repaired Gram has determinant at least (11/9)det G - 88 B_21.
For a=7 the bound w<=(480-d0)/32 ensures that changing a to 3 gives at least
(5/4)det G - 80 B_21. At every integer normalized cutoff above
sqrt(20 B_22)/2^22, these repaired determinants exceed both sharp exceptional
maxima. Thus there was only one exceptional entry and its repair is simple.
The determinant change for the reverse edit of size delta is exactly

    2 delta adj(G)_ij - delta^2 det G_{delete i,j}.

Every square case produced by the graph search is checked by direct
fraction-free elimination and the column test above.

## Exact searches for constructions at the original target

The two-sevens search starts with every simple parent above the lower bound
obtained by repairing two 7s. It tries all pairs of its 3-edges. Every trial
is checked using exact determinant updates. There are 34,492 labeled edge
choices (across one representative of each parent) reaching the target
before the perfect-square test. None passes that test.

A stronger repair bound handles -5 entries. In this paragraph F=det G,
C is the deletion of the two endpoints and d0=F/det C. Write

    r=(b+c)' C^-1 (b+c)/2,   s=(b-c)' C^-1 (b-c)/2.

Then w=(r-s)/2. With a=-5, d0<=(18-r)(28-s), hence s<=28-d0/18.
Expanding the product gives d0<=504+36w-r(46-s). All 21 entries of b+c
have absolute value at least 2 by the mod-4 normalization. Thus
r>=42/lambda_max(C). If lambda_max(C)<=63, substitution of r>=2/3 into
the last inequalities yields the following bound for the determinant F'
after changing -5 to -1.

    F' >= (299/243) F - (256/3) B_21.

If lambda_max(C)>=63, the fixed trace 483 and AM-GM on the other 20
eigenvalues give det C<=63*21^20. The function x((483-x)/20)^20 is
decreasing for x>=63. The earlier bound F'>=(11/9)F-88 det C proves
the same inequality since

    243*((256/3)*B_21 - 88*63*21^20) > 2*B_23.

For normalized squared determinants N=F/4^22 let b=B_21/4^22=1100000000000000.
The improved repair maps are f(N)=299N/243-256b/3 for -5 and
g(N)=5N/4-80b for 7. Both give strict increases for N>=T^2. Each repair
preserves positive definiteness by the two-dimensional Schur complement.

After repairing two 7s, or a 7 followed by two -5s, or four -5s, the resulting
Gram is simple because the applicable bound g(g(T^2)), f(f(g(T^2))), or
f^4(T^2) exceeds the largest determinant compatible with any remaining
exceptional entry. Enumerate every such simple parent using the same graph search,
and reverse precisely those edits, retaining all intermediate matrices above
the necessary lower bounds. Within repeated edits of the same type it suffices
to select increasing edge indices because the repair inequalities hold in
each order. Distinct labeled choices can represent isomorphic matrices.

For a parent use H=adj(G)/4^21, so that G^-1=H/(4N). Write d=+1 for a change
3 to 7, d=-1 for -1 to -5, and apply it to positions i,j and j,i. Then

    N1 = N + 2d H_ij + (H_ij^2 - H_ii H_jj)/N,

and the scaled adjugate at the next step is

    H1_uv = [N N1 H_uv + H_jj H_ui H_vi + H_ii H_uj H_vj
             - (H_ij+dN)(H_ui H_vj + H_uj H_vi)] / N^2.

These are the determinant lemma and the rank-two inverse update. The verifier
checks exact divisions and directly evaluates determinants for square cases.

```sh
python3 verify_order23.py --two-sevens ./verify_high_band
python3 verify_order23.py --mixed ./verify_high_band
python3 verify_order23.py --four-minus ./verify_high_band
```

## Copying at the original target

The strong Schur-complement criterion for finding unrestricted maxima has an
improvement for an adjacent non-twin pair. This also gives a complete search
procedure for simple Grams at the original target. The full simple-graph
search at that cutoff has not been run.

For a 3-pair with external columns b,c into C, define

    r=(b+c)' C^-1 (b+c)/2,    s=(b-c)' C^-1 (b-c)/2.

In this paragraph F=det G. In pair-sum and pair-difference coordinates,

    F / det C = (26-r)(20-s) - (u-v)^2/4.

Copy the external connections with the smaller value of u,v onto the other
vertex. The increase in F/det C is exactly

    s(6-r) + 20 |u-v| + (u-v)^2/4.

If b and c differ, some coordinate of b-c has absolute value at least 4.
Cauchy-Schwarz in the C^-1 metric, and C_jj=23, give s>=8/23. If r>=6,
positive definiteness implies F/det C <= 20(20-s) <= 9040/23. But

    23 T^2 - 9040 B_21/4^22 = 156082320068359375 > 0.

Thus every nontwin 3-pair can be copied with strict increase throughout the
target band. This argument also applies while keeping any specified endpoints
fixed, as long as the copied vertices are outside the specified endpoints.
Both copied Schur diagonal entries are positive and their two-dimensional
determinant increased, so the new matrix is positive definite.

Every simple Gram at the target can therefore be generated by reversing this
operation from a clique partition. With a fixed principal block K and simple
entries elsewhere, every reverse-search seed consists of free cliques with
identical cross entries into K within each clique. For the optional full
simple-graph search, --simple uses the sharper copying criterion. This mode
only processes Grams with off-diagonal entries -1 and 3.

## Three minus-five entries

All extraneous exceptional entries may be repaired with strict increase
while leaving three selected -5s alone. It therefore suffices to test exactly
three -5s, with every other off-diagonal entry either -1 or 3. Their three
edges form a triangle, a three-edge star, a three-edge path, a two-edge
path and a disjoint edge, or three disjoint edges. Pin their endpoints in K.
Enumerating the remaining entries in K up to permutations preserving those
three edges gives respectively 1,4,6,48,144 principal blocks.

If any completion for a given K reaches the target, a determinant-maximizing
one has the typed-clique structure by the improved copying argument. Every
profile v has entries in {-1,3} and

    (v' K^-1 v) B_22 <= 23 B_22 - (2^22 T)^2

by the one-vertex deletion bound. The file verify_three_minus.py enumerates
all such typed completions above threshold. It uses the same block determinant
and trace formula as verify_order23.py, with an additional affine trace
bound. Write A=adj(K), W=sum beta_i v_i' A v_i, U=sum beta_i v_i. For any
integer vector y, completing the square gives

    W + U' A U/R >=
    sum beta_i (8 v_i' A v_i + 2 y' v_i)/8 - R y' K y/(64 det K).

For each partition the program selects the strongest of nine explicitly
listed choices y=k(A*1-2*diag(A)), k=0,...,8, for its initial bound.
The same choice bounds all extensions of a partial assignment. Testing all
203 blocks gives zero qualifying completions. Thus every Gram in the band
has at most two -5s, even without requiring a sign factorization.

## A single seven with a single minus-five

For the 7-pair, in the sum and difference coordinates defined above,
d0=F/det C <= (30-r)(16-s) = 480 - 32w - s(46-r). Also r<=30-d0/16.
When the -5 shares an endpoint with the 7, b and c differ and s>=8/23.
Repairing the 7 therefore yields the normalized squared determinant

    N1 >= (231/184)N - (1808/23)b,   b=B_21/4^22.

For disjoint pairs use N1 >= (5/4)N - 80 b_minus, because C contains a -5.
The pinned-pair verification also checks b_minus=1042143554687500 at order
21. Taking the weaker of these two lower bounds at T^2 and then applying
f to the repaired -5 gives a simple parent of normalized root at least
691440705. The other exceptional counts have already been excluded.
The reverse search tests every assignment consisting of one reverse -5
edit and one reverse 7 edit, subject only to their necessary lower bounds.

```sh
python3 verify_three_minus.py
python3 verify_order23.py --one-of-each ./verify_high_band
```

## Conditional reverse search with two minus-fives

For two -5 entries pin their three or four endpoints. Produce every typed
seed at the target by holding the threshold fixed in the same enumeration.
The new reverse-search mode keeps pins distinct and colors all other twin
classes by size. It only deletes and copies free vertices. The proof above
gives completeness for each pinned block. For pruning the inverse quadratic,
add 4 to the diagonal degree bound of each pin for each exceptional pair
incident on it. This bounds the contribution of the corresponding symmetric
off-diagonal edit, by the two-dimensional positive semidefinite inequality.
All square cases are checked anew by Python using their full Gram matrices
and the two column tests.

For three endpoints the two -5s are (0,1) and (0,2). For four endpoints
they are (0,1) and (2,3). A mask records which other pairs, in increasing
lexicographic order, have entry 3. Each listed mask represents an orbit
of permutations preserving the exceptional pairs.

```sh
python3 verify_pinned.py ./verify_high_band 3 0 1
python3 verify_pinned.py ./verify_high_band 4 0 1 3 6 7 15
```

## An excluded configuration of 3-entries

Suppose a fixed 7 by 7 principal submatrix has 3 across the parts of K3,4
and -1 within each part. In the simple case the exact pinned search finds
one seed and one graph in the entire target band. Its 3-edge graph consists
of K3,4 and four disjoint copies of K4, without edges between components.
Its normalized squared determinant is

    440099578125000000 = 2^6 3^12 5^12 53.

This is not a square. If the original Gram had an exceptional entry outside
that specified principal submatrix, repairing it would increase the
normalized root to at least min(sqrt(f(T^2)),sqrt(g(T^2))) > 668181828.
Any further exceptional entries could also be repaired. The resulting
simple Gram would exceed the sharp upper limit sqrt(440099578125000000)
for this specified principal submatrix. Full 23-dimensional Bareiss elimination
independently checks every one of the 2800 symmetry-reduced first reverse
steps and confirms that only the original graph reaches the threshold. The prescribed induced
configuration is impossible for every sign Gram at the original target.

```sh
python3 verify_pinned.py ./verify_high_band K34
```

## A row and column identity

Both the rows and the columns can simultaneously be given even numbers of
minus signs. First switch the rows to accomplish this for the rows. The
number of remaining odd columns is now even, so switching those columns
preserves every row's parity. Write G=M M', Gc=M' M, and

    A=(G-24I+J)/4,   Ac=(Gc-24I+J)/4,
    v=(M 1+1)/4,     w=(M' 1+1)/4.

Both v and w are integer vectors with the same total. Let d=A 1. From
G 1=M(4w-1)=1+4d it follows that M w=v+d. In particular

    v_i + d_i = sum_j w_j (mod 2)

for each row. The analogous relation holds for the columns. Let a be the
sum of the entries of A above its diagonal and let e be the number of those
entries equal to -1 or 2 (the exceptional pairs). Define ac,ec from Ac.
The identity 1' G 1 = 23+8a gives a=2 sum w_j^2-sum w_j. In the target
band the entries above the diagonal of A belong to {-1,0,1,2}. Expanding
tr(G^2) gives 12673+16(a+4e). Interchanging rows and columns preserves this
trace. Consequently

    sum_i v_i^2 - sum_j w_j^2 = 2(e-ec).

These identities can be used to constrain a factor search for the remaining
Gram families.

## Recorded run totals

At the normalized cutoff 690000000 the simple search processed 1106554
graph isomorphism classes and 1320623 deletion classes. There were 255
square cases, all rejected by the first column test. No exceptional square
case was found in this band. This gives the unconditional strict inequality
|det M| < 2^22 * 690000000.

The exact reverse search for two 7s processed 5498 parents and found 34492
edge choices meeting the original threshold, with zero square determinants.
For two -5s and a 7, it processed 4766 parents and found no qualifying
child. For four -5s it processed 176909 parents and found no qualifying
child. For one -5 and one 7, it processed 459035 parents. Of 3599487 edit
choices meeting the target, 1120 had square determinant and every one
failed the first column test. The classification of three -5s described
above excludes all 203 pinned blocks before testing squareness.

For exactly two -5s the table gives the number of typed seeds, graphs with
vertices of K individually distinguished, and square cases. All listed
square cases failed the first column test.

| Number of pins | Mask | Seeds | Graphs | Squares |
|---:|---:|---:|---:|---:|
| 3 | 0 | 13296 | 121653 | 18 |
| 3 | 1 | 32488 | 881891 | 132 |
| 4 | 0 | 85169 | 1062289 | 24 |
| 4 | 1 | 55994 | 707640 | 46 |
| 4 | 3 | 1511 | 2259 | 0 |
| 4 | 6 | 25180 | 261728 | 36 |
| 4 | 7 | 11 | 11 | 0 |
| 4 | 15 | 0 | 0 | 0 |

In total this search covered 3037471 pinned graphs and rejected all 256 square
cases. Together with the three -5 bound and the searches for mixed entries
and two 7s, this proves that any qualifying sign Gram has at most one
exceptional pair. Its other off-diagonal entries all belong to {-1,3}.

The unrestricted maximum remains unresolved by these computations.
