"""Exact sum-of-squares certificate for a centered 4 by 4 permanent.

Run with Python 3. No packages or input files are required.

For a real 3 by 3 matrix T, put L = sum(T[i,j]**2) and Y = S T S^t,
where S is SIGN_ROWS below. This verifies the polynomial identity

    4032 L^3 + 441 L per(Y) = sum_{g,f} weight(f) f(gT)^2.

Here g runs through all independent row and column permutations, optionally
followed by transposition. The letters a through i denote the entries of T
in row-major order. A signed three-letter word denotes a cubic monomial.

Every real 4 by 4 matrix H with zero row and column sums is Y/4 for a
unique T, and L is the squared Frobenius norm of H. Dividing the identity
by 4032 L when L > 0 gives per(H) >= -L^2/28.
"""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product


SIGN_ROWS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
LETTERS = "abcdefghi"

# Each cubic is squared after substitution. Repeated words add their coefficients.
RECTANGLES = "bde bgh cdf cgi"
CENTER = "aaa aaa -abb -acc -add -agg aee aff ahh aii"
CUBICS = (
    (1920, "aee bde"),
    (1560, "aei"),
    (1620, "aei afh"),
    (567, "aaa " + RECTANGLES),
    (174, CENTER),
    (141, CENTER + " " + RECTANGLES),
    (1116, "add -agg -aee -aff ahh aii"),
    (288, "add add -agg -agg bde -bgh cdf -cgi"),
    (546, "aee -aff -ahh aii"),
    (1896, "aeh bdh beg"),
    (140, "-aeh afi -bdh -beg cdi cfg"),
)


def monomial(word):
    return "".join(sorted(word))


def sum_of_squares():
    result = Counter()
    for rows, columns in product(permutations(range(3)), repeat=2):
        for transpose in (False, True):
            images = [
                LETTERS[3 * rows[j] + columns[i]] if transpose
                else LETTERS[3 * rows[i] + columns[j]]
                for i, j in product(range(3), repeat=2)
            ]
            substitution = str.maketrans(LETTERS, "".join(images))
            for weight, expression in CUBICS:
                terms = [
                    (-1 if word.startswith("-") else 1,
                     word.lstrip("-").translate(substitution))
                    for word in expression.split()
                ]
                for (u, first), (v, second) in product(terms, repeat=2):
                    result[monomial(first + second)] += weight * u * v
    return result


def permanent_of_y():
    # Expand per(S T S^t) using the defining sum over 24 permutations.
    result = Counter()
    for perm in permutations(range(4)):
        partial = {"": 1}
        for i, j in enumerate(perm):
            extended = Counter()
            for a, b in product(range(3), repeat=2):
                sign = SIGN_ROWS[i][a] * SIGN_ROWS[j][b]
                letter = LETTERS[3 * a + b]
                for word, value in partial.items():
                    extended[monomial(word + letter)] += sign * value
            partial = extended
        result.update(partial)
    return result


def left_side():
    result = Counter()
    for a, b, c in product(LETTERS, repeat=3):
        result[monomial(a * 2 + b * 2 + c * 2)] += 4032
    for word, value in permanent_of_y().items():
        for a in LETTERS:
            result[monomial(a * 2 + word)] += 441 * value
    return result


def main():
    left = left_side()
    right = sum_of_squares()
    checked = 0
    for terms in combinations_with_replacement(LETTERS, 6):
        word = "".join(terms)
        if left[word] != right[word]:
            raise ArithmeticError(f"{word} has coefficients {left[word]} and {right[word]}")
        checked += 1
    print(f"Verified all {checked} degree-six coefficients with integer arithmetic.")


if __name__ == "__main__":
    main()
