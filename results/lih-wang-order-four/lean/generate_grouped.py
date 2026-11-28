#!/usr/bin/env python3
"""Generate a Lean statement of the published certificate; Lean checks its proof."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from verify_permanent_order_four import SIGN_ROWS, CUBICS, LETTERS, permanent_of_y

def expr(terms):
    return " + ".join(f"({coeff}) * " + " * ".join(word) for word, coeff in sorted(terms.items()) if coeff)

def times(a,b):
    r=Counter()
    for x,i in a.items():
        for y,j in b.items():
            r["".join(sorted(x+y))]+=i*j
    return +r if not any(v<0 for v in r.values()) else Counter({k:v for k,v in r.items() if v})

def horner(terms):
    terms={k:v for k,v in terms.items() if v}
    if not terms: return "0"
    parts = [str(terms[""])] if terms.get("") else []
    for letter in LETTERS:
        found = {k[1:]:v for k,v in terms.items() if k.startswith(letter)}
        if found: parts.append(f"{letter} * ({horner(found)})")
    return "(" + " + ".join(parts) + ")"

def cubic_terms():
    result = Counter()
    for rows, columns in product(permutations(range(3)), repeat=2):
        for transpose in (False, True):
            images = [LETTERS[3*rows[j]+columns[i]] if transpose else LETTERS[3*rows[i]+columns[j]]
                      for i,j in product(range(3), repeat=2)]
            tab = str.maketrans(LETTERS, "".join(images))
            for weight, expression in CUBICS:
                coeffs = Counter()
                for term in expression.split():
                    coeffs["".join(sorted(term.lstrip("-").translate(tab)))] += -1 if term.startswith("-") else 1
                # Replace each negative-leading cubic by its negative; squares are unchanged.
                coeffs = tuple(sorted((word, c) for word, c in coeffs.items() if c))
                if coeffs[0][1] < 0:
                    coeffs = tuple((word, -c) for word, c in coeffs)
                result[coeffs] += weight
    return result

args = " ".join(LETTERS)
out = '''import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace LihWangOrderFour

variable {R : Type*}

def L [CommRing R] (a b c d e f g h i : R) : R :=
  a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2 + i^2
'''
for i,j in product(range(4), repeat=2):
    terms = {k:SIGN_ROWS[i][p]*SIGN_ROWS[j][q] for k,(p,q) in zip(LETTERS,product(range(3),repeat=2))}
    out += f"\ndef y{i}{j} [CommRing R] ({args} : R) : R :=\n  {expr(terms)}\n"
out += f"\ndef permanentY [CommRing R] ({args} : R) : R :=\n  "
out += " +\n  ".join(" * ".join(f"(y{i}{j} {args})" for i,j in enumerate(p)) for p in permutations(range(4)))+"\n"
cs = cubic_terms()
print(len(cs))
groups = [list(cs.items())[i:i+12] for i in range(0,len(cs),12)]
for i, group in enumerate(groups):
    out += f"\ndef sos{i} [CommRing R] ({args} : R) : R :=\n  "
    out += " +\n  ".join(f"{weight} * ({expr(dict(terms))})^2" for terms, weight in group)+"\n"
out += f"\ndef sos [CommRing R] ({args} : R) : R :=\n  "
out += " +\n  ".join(f"sos{i} {args}" for i in range(len(groups)))+"\n"
from itertools import combinations

y = {(i,j):{k:SIGN_ROWS[i][q]*SIGN_ROWS[j][r] for k,(q,r) in zip(LETTERS,product(range(3),repeat=2))}
     for i,j in product(range(4),repeat=2)}
def yy(i,j,k,l):
    return f"((y{i}{j} {args}) * (y{k}{l} {args}) + (y{i}{l} {args}) * (y{k}{j} {args}))"

paired = []
for k,(j,l) in enumerate(combinations(range(4),2)):
    m,n = sorted(set(range(4))-{j,l})
    ts = [(0,j,1,l),(2,m,3,n)]
    polys = []
    for u,(a,b,c,d) in enumerate(ts):
        poly = times(y[a,b],y[c,d])
        poly.update(times(y[a,d],y[c,b]))
        polys.append(poly)
        out += f"\nprivate theorem pair{k}_{u} [CommRing R] ({args} : R) :\n    {yy(a,b,c,d)}"
        out += " =\n    " + horner(poly) + f" := by\n    unfold y{a}{b} y{a}{d} y{c}{b} y{c}{d}\n    ring\n"
    lhs = " * ".join(yy(*t) for t in ts)
    paired.append(lhs)
    out += f"\nprivate theorem pairprod{k} [CommRing R] ({args} : R) :\n    {lhs} =\n"
    out += "    " + horner(times(*polys)) + f" := by\n    rw [pair{k}_0, pair{k}_1]\n    ring\n"
out += f"\nprivate theorem pexp [CommRing R] ({args} : R) :\n    permanentY {args} =\n    {horner(permanent_of_y())} := by\n"
out += "    calc\n      _ = "+ " +\n          ".join(paired) + " := by unfold permanentY; ring\n"
out += "      _ = _ := by rw [" + ", ".join(f"pairprod{i}" for i in range(6)) + "]; ring\n"

sos_nonneg_proofs=[]
for k, group in enumerate(groups):
    normal=Counter()
    for terms,w in group:
        for m,c in times(dict(terms),dict(terms)).items():
            normal[m]+=c*w
    out += f"\nprivate theorem sexp{k} [CommRing R] ({args} : R) :\n    sos{k} {args} =\n    {horner(normal)} := by\n    unfold sos{k}\n    ring\n"
    out += f"\nprivate theorem spos{k} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] ({args} : R) :\n    0 ≤ sos{k} {args} := by unfold sos{k}; positivity\n"
    sos_nonneg_proofs.append(f"(spos{k} {args})")

out += f"\ntheorem published_sos_identity [CommRing R] ({args} : R) :\n    4032 * (L {args})^3 + 441 * L {args} * permanentY {args} = sos {args} := by\n"
out += "  unfold sos L\n  rw [pexp, " + ", ".join(f"sexp{i}" for i in range(len(groups))) + "]\n  ring\n"
out += f"\ntheorem sos_nonneg [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] ({args} : R) :\n    0 ≤ sos {args} := by\n"
case = sos_nonneg_proofs.pop(0)
for proof in sos_nonneg_proofs: case=f"(add_nonneg {case} {proof})"
out += f"  exact {case}\n"
out += Path(__file__).with_name("scalar.txt").read_text()
out += Path(__file__).with_name("quartic.txt").read_text()
out += "\nend LihWangOrderFour\n\n#print axioms LihWangOrderFour.published_sos_identity\n#print axioms LihWangOrderFour.sos_nonneg\n#print axioms LihWangOrderFour.scalar_permanent_gap\n#print axioms LihWangOrderFour.quartic_certificate_bound\n"
Path(__file__).with_name("LihWangSOS.lean").write_text(out)
