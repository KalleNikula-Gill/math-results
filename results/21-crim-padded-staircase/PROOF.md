# Complete solution of CRIM Conjecture 5 (padded staircases)

Let
```
PS_n = [n,n,n−1,…,1]    (so PS_1=[1,1]).
```
Its normal Sprague–Grundy value is 2 for n=1,3; 5 for n=5; 1 for even n≥6; and 3 for all other positive n.

## Previously proved ingredients

Write A for boundary block (1,1), and X for (1,2); the latter represents HVV in the boundary word. Let k be the boundary block count and f the minimum of k and the sum of the eligible prefix/suffix lengths. Recall from the solution of Conjecture 1:
- An even-perimeter word has g=0 exactly when f is even.
- Parity-preserving moves peel just the first L block, if present, or the last R block, if present. A block (a,b) is L iff a=1 and b is odd, and R iff b=1 and a is odd.
- Each move lowers k by at most one.

The complete staircase proof (Conjecture 4) established the following results for arbitrary exponent sizes:
1. Every even-perimeter word with at least eight blocks has g in {0,2}, with g=0 iff f is even.
2. If i+j is odd and at least 5, the odd near-staircase word A^i X A^j has g=1 exactly when i>j.
3. The (unpadded) staircase S_n has g=2 for odd n≥7.

See [the staircase proof and global low-nimber theorem](../20-crim-staircase-grundy/Proof.html) and its [even-word companion](../20-crim-staircase-grundy/even_one_exclusion.md), both included in this ZIP.

## Uniform argument

The padded staircase has boundary word A^{n−1}X, with k=n and odd perimeter 2n+1. If n≥6 is even, then i=n−1 is odd and at least 5, while j=0. Ingredient 2 gives g(PS_n)=1.

Now suppose n≥9 is odd. Its only odd-perimeter option is the first-block peel, since the last block X is not R. That option is PS_{n−1}, of value 1 by the preceding paragraph. Every even-perimeter option has at least n−1≥8 blocks, so by ingredient 1 it has value 0 or 2. Both occur:
- Deleting the H of the last block X merges its two V steps with the preceding A, giving A^{n−2}(1,3). All its n−1 blocks are L, so f=n−1 is even, and the value is 0.
- Deleting one of the V steps of X gives A^n, the ordinary staircase, whose value is 2 by ingredient 3.

Thus the exact option-value set is {0,1,2}, so g(PS_n)=3.

## Small inputs

The remaining inputs are exactly n=1,2,3,4,5,7. Independent raw partition recursion `check.py` also checks n=6 and gives these exact sets:

| n | Distinct options' Grundy values | mex |
|---|---|---:|
| 1 | {0,1} | 2 |
| 2 | {0,1,2} | 3 |
| 3 | {0,1,3} | 2 |
| 4 | {0,1,2,4} | 3 |
| 5 | {0,1,2,3,4} | 5 |
| 6 | {0,2,4,5} | 1 |
| 7 | {0,1,2,4} | 3 |

The checker takes the mex of the results of independent part deletions in the partition and its conjugate; it does not assume the boundary-block results for these small inputs. Running `python check.py` reproduces the table. Together with the uniform arguments, this covers every positive n.
