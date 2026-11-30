#!/usr/bin/env python3
"""Dependency-free exact verifier for the Song A350780 counterexample."""
from math import gcd, isqrt

P_DECIMAL = 2248236482316792976786964665292968461331995642040323695103204678086758515245772117788919871231593415601328084363424021522680865363439087937903441584820738187206171506901838003018676481262351763229728833537
p_DECIMAL = 4496472964633585953573929330585936922663991284080647390206409356173517030491544235577839742463186831202656168726848043045361730726878175875806883169641476374412343013803676006037352962524703526459457667073


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def certify_2_3_smooth_predecessor(n, a, b, witness):
    require(n - 1 == 2**a * 3**b, "incorrect complete factorization of n-1")
    require(pow(witness, n - 1, n) == 1, "Fermat-power check failed")
    for q in (2, 3):
        require(gcd(pow(witness, (n - 1) // q, n) - 1, n) == 1,
                "order exclusion failed for q = " + str(q))
    # Order(witness mod n) divides n-1. The two preceding tests exclude
    # every proper divisor because 2 and 3 are the only prime factors.
    # Thus phi(n) >= order = n-1, which forces n prime.


def main():
    u, v = 349, 211
    X = 2**(u-3) * 3**(v-1)
    P, p = X + 1, 2*X + 1
    require((P, p) == (P_DECIMAL, p_DECIMAL), "decimal transcription mismatch")
    require(trial_prime(u) and trial_prime(v), "parameters not both prime")
    certify_2_3_smooth_predecessor(P, 346, 210, 7)
    certify_2_3_smooth_predecessor(p, 347, 210, 7)
    require(p*p - 1 == 2**348 * 3**210 * P and P > 3,
            "incorrect exact factorization of p^2-1")
    N = (348+1) * (210+1) * 2
    require(N == 2*349*211 == 147278 and N > 518,
            "divisor count is not the claimed counterexample")
    print("P =", P)
    print("p =", p)
    print("Both primes certified by witness 7.")
    print("Decimal digits of p:", len(str(p)))
    print("p^2 - 1 = 2^348 * 3^210 * P")
    print("tau(p^2 - 1) = 147278 = 2 * 211 * 349; Omega(147278) = 3.")


if __name__ == "__main__":
    main()
