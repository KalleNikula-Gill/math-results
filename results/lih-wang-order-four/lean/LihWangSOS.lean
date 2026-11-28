import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace LihWangOrderFour

variable {R : Type*}

def L [CommRing R] (a b c d e f g h i : R) : R :=
  a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2 + i^2

def y00 [CommRing R] (a b c d e f g h i : R) : R :=
  (1) * a + (1) * b + (1) * c + (1) * d + (1) * e + (1) * f + (1) * g + (1) * h + (1) * i

def y01 [CommRing R] (a b c d e f g h i : R) : R :=
  (1) * a + (-1) * b + (-1) * c + (1) * d + (-1) * e + (-1) * f + (1) * g + (-1) * h + (-1) * i

def y02 [CommRing R] (a b c d e f g h i : R) : R :=
  (-1) * a + (1) * b + (-1) * c + (-1) * d + (1) * e + (-1) * f + (-1) * g + (1) * h + (-1) * i

def y03 [CommRing R] (a b c d e f g h i : R) : R :=
  (-1) * a + (-1) * b + (1) * c + (-1) * d + (-1) * e + (1) * f + (-1) * g + (-1) * h + (1) * i

def y10 [CommRing R] (a b c d e f g h i : R) : R :=
  (1) * a + (1) * b + (1) * c + (-1) * d + (-1) * e + (-1) * f + (-1) * g + (-1) * h + (-1) * i

def y11 [CommRing R] (a b c d e f g h i : R) : R :=
  (1) * a + (-1) * b + (-1) * c + (-1) * d + (1) * e + (1) * f + (-1) * g + (1) * h + (1) * i

def y12 [CommRing R] (a b c d e f g h i : R) : R :=
  (-1) * a + (1) * b + (-1) * c + (1) * d + (-1) * e + (1) * f + (1) * g + (-1) * h + (1) * i

def y13 [CommRing R] (a b c d e f g h i : R) : R :=
  (-1) * a + (-1) * b + (1) * c + (1) * d + (1) * e + (-1) * f + (1) * g + (1) * h + (-1) * i

def y20 [CommRing R] (a b c d e f g h i : R) : R :=
  (-1) * a + (-1) * b + (-1) * c + (1) * d + (1) * e + (1) * f + (-1) * g + (-1) * h + (-1) * i

def y21 [CommRing R] (a b c d e f g h i : R) : R :=
  (-1) * a + (1) * b + (1) * c + (1) * d + (-1) * e + (-1) * f + (-1) * g + (1) * h + (1) * i

def y22 [CommRing R] (a b c d e f g h i : R) : R :=
  (1) * a + (-1) * b + (1) * c + (-1) * d + (1) * e + (-1) * f + (1) * g + (-1) * h + (1) * i

def y23 [CommRing R] (a b c d e f g h i : R) : R :=
  (1) * a + (1) * b + (-1) * c + (-1) * d + (-1) * e + (1) * f + (1) * g + (1) * h + (-1) * i

def y30 [CommRing R] (a b c d e f g h i : R) : R :=
  (-1) * a + (-1) * b + (-1) * c + (-1) * d + (-1) * e + (-1) * f + (1) * g + (1) * h + (1) * i

def y31 [CommRing R] (a b c d e f g h i : R) : R :=
  (-1) * a + (1) * b + (1) * c + (-1) * d + (1) * e + (1) * f + (1) * g + (-1) * h + (-1) * i

def y32 [CommRing R] (a b c d e f g h i : R) : R :=
  (1) * a + (-1) * b + (1) * c + (1) * d + (-1) * e + (1) * f + (-1) * g + (1) * h + (-1) * i

def y33 [CommRing R] (a b c d e f g h i : R) : R :=
  (1) * a + (1) * b + (-1) * c + (1) * d + (1) * e + (-1) * f + (-1) * g + (-1) * h + (1) * i

def permanentY [CommRing R] (a b c d e f g h i : R) : R :=
  (y00 a b c d e f g h i) * (y11 a b c d e f g h i) * (y22 a b c d e f g h i) * (y33 a b c d e f g h i) +
  (y00 a b c d e f g h i) * (y11 a b c d e f g h i) * (y23 a b c d e f g h i) * (y32 a b c d e f g h i) +
  (y00 a b c d e f g h i) * (y12 a b c d e f g h i) * (y21 a b c d e f g h i) * (y33 a b c d e f g h i) +
  (y00 a b c d e f g h i) * (y12 a b c d e f g h i) * (y23 a b c d e f g h i) * (y31 a b c d e f g h i) +
  (y00 a b c d e f g h i) * (y13 a b c d e f g h i) * (y21 a b c d e f g h i) * (y32 a b c d e f g h i) +
  (y00 a b c d e f g h i) * (y13 a b c d e f g h i) * (y22 a b c d e f g h i) * (y31 a b c d e f g h i) +
  (y01 a b c d e f g h i) * (y10 a b c d e f g h i) * (y22 a b c d e f g h i) * (y33 a b c d e f g h i) +
  (y01 a b c d e f g h i) * (y10 a b c d e f g h i) * (y23 a b c d e f g h i) * (y32 a b c d e f g h i) +
  (y01 a b c d e f g h i) * (y12 a b c d e f g h i) * (y20 a b c d e f g h i) * (y33 a b c d e f g h i) +
  (y01 a b c d e f g h i) * (y12 a b c d e f g h i) * (y23 a b c d e f g h i) * (y30 a b c d e f g h i) +
  (y01 a b c d e f g h i) * (y13 a b c d e f g h i) * (y20 a b c d e f g h i) * (y32 a b c d e f g h i) +
  (y01 a b c d e f g h i) * (y13 a b c d e f g h i) * (y22 a b c d e f g h i) * (y30 a b c d e f g h i) +
  (y02 a b c d e f g h i) * (y10 a b c d e f g h i) * (y21 a b c d e f g h i) * (y33 a b c d e f g h i) +
  (y02 a b c d e f g h i) * (y10 a b c d e f g h i) * (y23 a b c d e f g h i) * (y31 a b c d e f g h i) +
  (y02 a b c d e f g h i) * (y11 a b c d e f g h i) * (y20 a b c d e f g h i) * (y33 a b c d e f g h i) +
  (y02 a b c d e f g h i) * (y11 a b c d e f g h i) * (y23 a b c d e f g h i) * (y30 a b c d e f g h i) +
  (y02 a b c d e f g h i) * (y13 a b c d e f g h i) * (y20 a b c d e f g h i) * (y31 a b c d e f g h i) +
  (y02 a b c d e f g h i) * (y13 a b c d e f g h i) * (y21 a b c d e f g h i) * (y30 a b c d e f g h i) +
  (y03 a b c d e f g h i) * (y10 a b c d e f g h i) * (y21 a b c d e f g h i) * (y32 a b c d e f g h i) +
  (y03 a b c d e f g h i) * (y10 a b c d e f g h i) * (y22 a b c d e f g h i) * (y31 a b c d e f g h i) +
  (y03 a b c d e f g h i) * (y11 a b c d e f g h i) * (y20 a b c d e f g h i) * (y32 a b c d e f g h i) +
  (y03 a b c d e f g h i) * (y11 a b c d e f g h i) * (y22 a b c d e f g h i) * (y30 a b c d e f g h i) +
  (y03 a b c d e f g h i) * (y12 a b c d e f g h i) * (y20 a b c d e f g h i) * (y31 a b c d e f g h i) +
  (y03 a b c d e f g h i) * (y12 a b c d e f g h i) * (y21 a b c d e f g h i) * (y30 a b c d e f g h i)

def sos0 [CommRing R] (a b c d e f g h i : R) : R :=
  3840 * ((1) * a * e * e + (1) * b * d * e)^2 +
  18720 * ((1) * a * e * i)^2 +
  12960 * ((1) * a * e * i + (1) * a * f * h)^2 +
  4536 * ((1) * a * a * a + (1) * b * d * e + (1) * b * g * h + (1) * c * d * f + (1) * c * g * i)^2 +
  1392 * ((2) * a * a * a + (-1) * a * b * b + (-1) * a * c * c + (-1) * a * d * d + (1) * a * e * e + (1) * a * f * f + (-1) * a * g * g + (1) * a * h * h + (1) * a * i * i)^2 +
  1128 * ((2) * a * a * a + (-1) * a * b * b + (-1) * a * c * c + (-1) * a * d * d + (1) * a * e * e + (1) * a * f * f + (-1) * a * g * g + (1) * a * h * h + (1) * a * i * i + (1) * b * d * e + (1) * b * g * h + (1) * c * d * f + (1) * c * g * i)^2 +
  4464 * ((1) * a * d * d + (-1) * a * e * e + (-1) * a * f * f + (-1) * a * g * g + (1) * a * h * h + (1) * a * i * i)^2 +
  1152 * ((2) * a * d * d + (-2) * a * g * g + (1) * b * d * e + (-1) * b * g * h + (1) * c * d * f + (-1) * c * g * i)^2 +
  4368 * ((1) * a * e * e + (-1) * a * f * f + (-1) * a * h * h + (1) * a * i * i)^2 +
  11376 * ((1) * a * e * h + (1) * b * d * h + (1) * b * e * g)^2 +
  1680 * ((1) * a * e * h + (-1) * a * f * i + (1) * b * d * h + (1) * b * e * g + (-1) * c * d * i + (-1) * c * f * g)^2 +
  4464 * ((1) * a * b * b + (-1) * a * c * c + (-1) * a * e * e + (1) * a * f * f + (-1) * a * h * h + (1) * a * i * i)^2

def sos1 [CommRing R] (a b c d e f g h i : R) : R :=
  1152 * ((2) * a * b * b + (-2) * a * c * c + (1) * b * d * e + (1) * b * g * h + (-1) * c * d * f + (-1) * c * g * i)^2 +
  11376 * ((1) * a * e * f + (1) * b * d * f + (1) * c * d * e)^2 +
  1680 * ((1) * a * e * f + (-1) * a * h * i + (1) * b * d * f + (-1) * b * g * i + (1) * c * d * e + (-1) * c * g * h)^2 +
  3840 * ((1) * a * f * f + (1) * c * d * f)^2 +
  18720 * ((1) * a * f * h)^2 +
  11376 * ((1) * a * f * i + (1) * c * d * i + (1) * c * f * g)^2 +
  3840 * ((1) * a * d * e + (1) * b * d * d)^2 +
  18720 * ((1) * b * d * i)^2 +
  12960 * ((1) * b * d * i + (1) * b * f * g)^2 +
  4536 * ((1) * a * d * e + (1) * a * g * h + (1) * b * b * b + (1) * c * e * f + (1) * c * h * i)^2 +
  1392 * ((1) * a * a * b + (-2) * b * b * b + (1) * b * c * c + (-1) * b * d * d + (1) * b * e * e + (-1) * b * f * f + (-1) * b * g * g + (1) * b * h * h + (-1) * b * i * i)^2 +
  1128 * ((1) * a * a * b + (-1) * a * d * e + (-1) * a * g * h + (-2) * b * b * b + (1) * b * c * c + (-1) * b * d * d + (1) * b * e * e + (-1) * b * f * f + (-1) * b * g * g + (1) * b * h * h + (-1) * b * i * i + (-1) * c * e * f + (-1) * c * h * i)^2

def sos2 [CommRing R] (a b c d e f g h i : R) : R :=
  4464 * ((1) * b * d * d + (-1) * b * e * e + (1) * b * f * f + (-1) * b * g * g + (1) * b * h * h + (-1) * b * i * i)^2 +
  1152 * ((1) * a * d * e + (-1) * a * g * h + (2) * b * e * e + (-2) * b * h * h + (1) * c * e * f + (-1) * c * h * i)^2 +
  4368 * ((1) * b * d * d + (-1) * b * f * f + (-1) * b * g * g + (1) * b * i * i)^2 +
  11376 * ((1) * a * d * h + (1) * a * e * g + (1) * b * d * g)^2 +
  1680 * ((1) * a * d * h + (1) * a * e * g + (1) * b * d * g + (-1) * b * f * i + (-1) * c * e * i + (-1) * c * f * h)^2 +
  4464 * ((1) * a * a * b + (-1) * b * c * c + (-1) * b * d * d + (1) * b * f * f + (-1) * b * g * g + (1) * b * i * i)^2 +
  1152 * ((2) * a * a * b + (1) * a * d * e + (1) * a * g * h + (-2) * b * c * c + (-1) * c * e * f + (-1) * c * h * i)^2 +
  3840 * ((1) * b * f * f + (1) * c * e * f)^2 +
  18720 * ((1) * b * f * g)^2 +
  11376 * ((1) * b * f * i + (1) * c * e * i + (1) * c * f * h)^2 +
  3840 * ((1) * a * d * f + (1) * c * d * d)^2 +
  18720 * ((1) * c * d * h)^2

def sos3 [CommRing R] (a b c d e f g h i : R) : R :=
  12960 * ((1) * c * d * h + (1) * c * e * g)^2 +
  4536 * ((1) * a * d * f + (1) * a * g * i + (1) * b * e * f + (1) * b * h * i + (1) * c * c * c)^2 +
  1392 * ((1) * a * a * c + (1) * b * b * c + (-2) * c * c * c + (-1) * c * d * d + (-1) * c * e * e + (1) * c * f * f + (-1) * c * g * g + (-1) * c * h * h + (1) * c * i * i)^2 +
  1128 * ((1) * a * a * c + (-1) * a * d * f + (-1) * a * g * i + (1) * b * b * c + (-1) * b * e * f + (-1) * b * h * i + (-2) * c * c * c + (-1) * c * d * d + (-1) * c * e * e + (1) * c * f * f + (-1) * c * g * g + (-1) * c * h * h + (1) * c * i * i)^2 +
  4464 * ((1) * c * d * d + (1) * c * e * e + (-1) * c * f * f + (-1) * c * g * g + (-1) * c * h * h + (1) * c * i * i)^2 +
  1152 * ((1) * a * d * f + (-1) * a * g * i + (1) * b * e * f + (-1) * b * h * i + (2) * c * f * f + (-2) * c * i * i)^2 +
  4368 * ((1) * c * d * d + (-1) * c * e * e + (-1) * c * g * g + (1) * c * h * h)^2 +
  11376 * ((1) * a * d * i + (1) * a * f * g + (1) * c * d * g)^2 +
  1680 * ((1) * a * d * i + (1) * a * f * g + (-1) * b * e * i + (-1) * b * f * h + (1) * c * d * g + (-1) * c * e * h)^2 +
  4464 * ((1) * a * a * c + (-1) * b * b * c + (-1) * c * d * d + (1) * c * e * e + (-1) * c * g * g + (1) * c * h * h)^2 +
  1152 * ((2) * a * a * c + (1) * a * d * f + (1) * a * g * i + (-2) * b * b * c + (-1) * b * e * f + (-1) * b * h * i)^2 +
  3840 * ((1) * b * e * f + (1) * c * e * e)^2

def sos4 [CommRing R] (a b c d e f g h i : R) : R :=
  18720 * ((1) * c * e * g)^2 +
  11376 * ((1) * b * e * i + (1) * b * f * h + (1) * c * e * h)^2 +
  3840 * ((1) * a * h * h + (1) * b * g * h)^2 +
  11376 * ((1) * a * h * i + (1) * b * g * i + (1) * c * g * h)^2 +
  3840 * ((1) * a * i * i + (1) * c * g * i)^2 +
  3840 * ((1) * a * g * h + (1) * b * g * g)^2 +
  3840 * ((1) * b * i * i + (1) * c * h * i)^2 +
  3840 * ((1) * a * g * i + (1) * c * g * g)^2 +
  3840 * ((1) * b * h * i + (1) * c * h * h)^2 +
  3840 * ((1) * a * b * e + (1) * b * b * d)^2 +
  12960 * ((1) * b * d * i + (1) * c * d * h)^2 +
  4536 * ((1) * a * b * e + (1) * a * c * f + (1) * d * d * d + (1) * e * g * h + (1) * f * g * i)^2

def sos5 [CommRing R] (a b c d e f g h i : R) : R :=
  1392 * ((1) * a * a * d + (-1) * b * b * d + (-1) * c * c * d + (-2) * d * d * d + (1) * d * e * e + (1) * d * f * f + (1) * d * g * g + (-1) * d * h * h + (-1) * d * i * i)^2 +
  1128 * ((1) * a * a * d + (-1) * a * b * e + (-1) * a * c * f + (-1) * b * b * d + (-1) * c * c * d + (-2) * d * d * d + (1) * d * e * e + (1) * d * f * f + (1) * d * g * g + (-1) * d * h * h + (-1) * d * i * i + (-1) * e * g * h + (-1) * f * g * i)^2 +
  4464 * ((1) * a * a * d + (-1) * b * b * d + (-1) * c * c * d + (-1) * d * g * g + (1) * d * h * h + (1) * d * i * i)^2 +
  1152 * ((2) * a * a * d + (1) * a * b * e + (1) * a * c * f + (-2) * d * g * g + (-1) * e * g * h + (-1) * f * g * i)^2 +
  4368 * ((1) * b * b * d + (-1) * c * c * d + (-1) * d * h * h + (1) * d * i * i)^2 +
  4464 * ((1) * b * b * d + (-1) * c * c * d + (-1) * d * e * e + (1) * d * f * f + (1) * d * h * h + (-1) * d * i * i)^2 +
  1152 * ((1) * a * b * e + (-1) * a * c * f + (2) * d * e * e + (-2) * d * f * f + (1) * e * g * h + (-1) * f * g * i)^2 +
  11376 * ((1) * a * b * f + (1) * a * c * e + (1) * b * c * d)^2 +
  1680 * ((1) * a * b * f + (1) * a * c * e + (1) * b * c * d + (-1) * d * h * i + (-1) * e * g * i + (-1) * f * g * h)^2 +
  3840 * ((1) * a * c * f + (1) * c * c * d)^2 +
  3840 * ((1) * a * a * e + (1) * a * b * d)^2 +
  12960 * ((1) * a * e * i + (1) * c * e * g)^2

def sos6 [CommRing R] (a b c d e f g h i : R) : R :=
  4536 * ((1) * a * b * d + (1) * b * c * f + (1) * d * g * h + (1) * e * e * e + (1) * f * h * i)^2 +
  1392 * ((1) * a * a * e + (-1) * b * b * e + (1) * c * c * e + (-1) * d * d * e + (2) * e * e * e + (-1) * e * f * f + (1) * e * g * g + (-1) * e * h * h + (1) * e * i * i)^2 +
  1128 * ((1) * a * a * e + (1) * a * b * d + (-1) * b * b * e + (1) * b * c * f + (1) * c * c * e + (-1) * d * d * e + (1) * d * g * h + (2) * e * e * e + (-1) * e * f * f + (1) * e * g * g + (-1) * e * h * h + (1) * e * i * i + (1) * f * h * i)^2 +
  4464 * ((1) * a * a * e + (-1) * b * b * e + (1) * c * c * e + (-1) * e * g * g + (1) * e * h * h + (-1) * e * i * i)^2 +
  1152 * ((1) * a * b * d + (2) * b * b * e + (1) * b * c * f + (-1) * d * g * h + (-2) * e * h * h + (-1) * f * h * i)^2 +
  4368 * ((1) * a * a * e + (-1) * c * c * e + (-1) * e * g * g + (1) * e * i * i)^2 +
  4464 * ((1) * a * a * e + (-1) * c * c * e + (-1) * d * d * e + (1) * e * f * f + (1) * e * g * g + (-1) * e * i * i)^2 +
  1152 * ((1) * a * b * d + (-1) * b * c * f + (2) * d * d * e + (1) * d * g * h + (-2) * e * f * f + (-1) * f * h * i)^2 +
  3840 * ((1) * b * c * f + (1) * c * c * e)^2 +
  3840 * ((1) * a * a * f + (1) * a * c * d)^2 +
  12960 * ((1) * a * f * h + (1) * b * f * g)^2 +
  4536 * ((1) * a * c * d + (1) * b * c * e + (1) * d * g * i + (1) * e * h * i + (1) * f * f * f)^2

def sos7 [CommRing R] (a b c d e f g h i : R) : R :=
  1392 * ((1) * a * a * f + (1) * b * b * f + (-1) * c * c * f + (-1) * d * d * f + (-1) * e * e * f + (2) * f * f * f + (1) * f * g * g + (1) * f * h * h + (-1) * f * i * i)^2 +
  1128 * ((1) * a * a * f + (1) * a * c * d + (1) * b * b * f + (1) * b * c * e + (-1) * c * c * f + (-1) * d * d * f + (1) * d * g * i + (-1) * e * e * f + (1) * e * h * i + (2) * f * f * f + (1) * f * g * g + (1) * f * h * h + (-1) * f * i * i)^2 +
  4464 * ((1) * a * a * f + (1) * b * b * f + (-1) * c * c * f + (-1) * f * g * g + (-1) * f * h * h + (1) * f * i * i)^2 +
  1152 * ((1) * a * c * d + (1) * b * c * e + (2) * c * c * f + (-1) * d * g * i + (-1) * e * h * i + (-2) * f * i * i)^2 +
  4368 * ((1) * a * a * f + (-1) * b * b * f + (-1) * f * g * g + (1) * f * h * h)^2 +
  4464 * ((1) * a * a * f + (-1) * b * b * f + (-1) * d * d * f + (1) * e * e * f + (1) * f * g * g + (-1) * f * h * h)^2 +
  1152 * ((1) * a * c * d + (-1) * b * c * e + (2) * d * d * f + (1) * d * g * i + (-2) * e * e * f + (-1) * e * h * i)^2 +
  3840 * ((1) * b * b * f + (1) * b * c * e)^2 +
  3840 * ((1) * d * h * h + (1) * e * g * h)^2 +
  11376 * ((1) * d * h * i + (1) * e * g * i + (1) * f * g * h)^2 +
  3840 * ((1) * d * i * i + (1) * f * g * i)^2 +
  3840 * ((1) * d * g * h + (1) * e * g * g)^2

def sos8 [CommRing R] (a b c d e f g h i : R) : R :=
  3840 * ((1) * e * i * i + (1) * f * h * i)^2 +
  3840 * ((1) * d * g * i + (1) * f * g * g)^2 +
  3840 * ((1) * e * h * i + (1) * f * h * h)^2 +
  3840 * ((1) * a * b * h + (1) * b * b * g)^2 +
  12960 * ((1) * b * f * g + (1) * c * e * g)^2 +
  4536 * ((1) * a * b * h + (1) * a * c * i + (1) * d * e * h + (1) * d * f * i + (1) * g * g * g)^2 +
  1392 * ((1) * a * a * g + (-1) * b * b * g + (-1) * c * c * g + (1) * d * d * g + (-1) * e * e * g + (-1) * f * f * g + (-2) * g * g * g + (1) * g * h * h + (1) * g * i * i)^2 +
  1128 * ((1) * a * a * g + (-1) * a * b * h + (-1) * a * c * i + (-1) * b * b * g + (-1) * c * c * g + (1) * d * d * g + (-1) * d * e * h + (-1) * d * f * i + (-1) * e * e * g + (-1) * f * f * g + (-2) * g * g * g + (1) * g * h * h + (1) * g * i * i)^2 +
  4464 * ((1) * a * a * g + (-1) * b * b * g + (-1) * c * c * g + (-1) * d * d * g + (1) * e * e * g + (1) * f * f * g)^2 +
  1152 * ((2) * a * a * g + (1) * a * b * h + (1) * a * c * i + (-2) * d * d * g + (-1) * d * e * h + (-1) * d * f * i)^2 +
  4368 * ((1) * b * b * g + (-1) * c * c * g + (-1) * e * e * g + (1) * f * f * g)^2 +
  4464 * ((1) * b * b * g + (-1) * c * c * g + (1) * e * e * g + (-1) * f * f * g + (-1) * g * h * h + (1) * g * i * i)^2

def sos9 [CommRing R] (a b c d e f g h i : R) : R :=
  1152 * ((1) * a * b * h + (-1) * a * c * i + (1) * d * e * h + (-1) * d * f * i + (2) * g * h * h + (-2) * g * i * i)^2 +
  11376 * ((1) * a * b * i + (1) * a * c * h + (1) * b * c * g)^2 +
  1680 * ((1) * a * b * i + (1) * a * c * h + (1) * b * c * g + (-1) * d * e * i + (-1) * d * f * h + (-1) * e * f * g)^2 +
  3840 * ((1) * a * c * i + (1) * c * c * g)^2 +
  3840 * ((1) * a * a * h + (1) * a * b * g)^2 +
  12960 * ((1) * a * f * h + (1) * c * d * h)^2 +
  4536 * ((1) * a * b * g + (1) * b * c * i + (1) * d * e * g + (1) * e * f * i + (1) * h * h * h)^2 +
  1392 * ((1) * a * a * h + (-1) * b * b * h + (1) * c * c * h + (1) * d * d * h + (-1) * e * e * h + (1) * f * f * h + (-1) * g * g * h + (2) * h * h * h + (-1) * h * i * i)^2 +
  1128 * ((1) * a * a * h + (1) * a * b * g + (-1) * b * b * h + (1) * b * c * i + (1) * c * c * h + (1) * d * d * h + (1) * d * e * g + (-1) * e * e * h + (1) * e * f * i + (1) * f * f * h + (-1) * g * g * h + (2) * h * h * h + (-1) * h * i * i)^2 +
  4464 * ((1) * a * a * h + (-1) * b * b * h + (1) * c * c * h + (-1) * d * d * h + (1) * e * e * h + (-1) * f * f * h)^2 +
  1152 * ((1) * a * b * g + (2) * b * b * h + (1) * b * c * i + (-1) * d * e * g + (-2) * e * e * h + (-1) * e * f * i)^2 +
  4368 * ((1) * a * a * h + (-1) * c * c * h + (-1) * d * d * h + (1) * f * f * h)^2

def sos10 [CommRing R] (a b c d e f g h i : R) : R :=
  4464 * ((1) * a * a * h + (-1) * c * c * h + (1) * d * d * h + (-1) * f * f * h + (-1) * g * g * h + (1) * h * i * i)^2 +
  1152 * ((1) * a * b * g + (-1) * b * c * i + (1) * d * e * g + (-1) * e * f * i + (2) * g * g * h + (-2) * h * i * i)^2 +
  3840 * ((1) * b * c * i + (1) * c * c * h)^2 +
  3840 * ((1) * a * a * i + (1) * a * c * g)^2 +
  12960 * ((1) * a * e * i + (1) * b * d * i)^2 +
  4536 * ((1) * a * c * g + (1) * b * c * h + (1) * d * f * g + (1) * e * f * h + (1) * i * i * i)^2 +
  1392 * ((1) * a * a * i + (1) * b * b * i + (-1) * c * c * i + (1) * d * d * i + (1) * e * e * i + (-1) * f * f * i + (-1) * g * g * i + (-1) * h * h * i + (2) * i * i * i)^2 +
  1128 * ((1) * a * a * i + (1) * a * c * g + (1) * b * b * i + (1) * b * c * h + (-1) * c * c * i + (1) * d * d * i + (1) * d * f * g + (1) * e * e * i + (1) * e * f * h + (-1) * f * f * i + (-1) * g * g * i + (-1) * h * h * i + (2) * i * i * i)^2 +
  4464 * ((1) * a * a * i + (1) * b * b * i + (-1) * c * c * i + (-1) * d * d * i + (-1) * e * e * i + (1) * f * f * i)^2 +
  1152 * ((1) * a * c * g + (1) * b * c * h + (2) * c * c * i + (-1) * d * f * g + (-1) * e * f * h + (-2) * f * f * i)^2 +
  4368 * ((1) * a * a * i + (-1) * b * b * i + (-1) * d * d * i + (1) * e * e * i)^2 +
  4464 * ((1) * a * a * i + (-1) * b * b * i + (1) * d * d * i + (-1) * e * e * i + (-1) * g * g * i + (1) * h * h * i)^2

def sos11 [CommRing R] (a b c d e f g h i : R) : R :=
  1152 * ((1) * a * c * g + (-1) * b * c * h + (1) * d * f * g + (-1) * e * f * h + (2) * g * g * i + (-2) * h * h * i)^2 +
  3840 * ((1) * b * b * i + (1) * b * c * h)^2 +
  3840 * ((1) * d * e * h + (1) * e * e * g)^2 +
  11376 * ((1) * d * e * i + (1) * d * f * h + (1) * e * f * g)^2 +
  3840 * ((1) * d * f * i + (1) * f * f * g)^2 +
  3840 * ((1) * d * d * h + (1) * d * e * g)^2 +
  3840 * ((1) * e * f * i + (1) * f * f * h)^2 +
  3840 * ((1) * d * d * i + (1) * d * f * g)^2 +
  3840 * ((1) * e * e * i + (1) * e * f * h)^2

def sos [CommRing R] (a b c d e f g h i : R) : R :=
  sos0 a b c d e f g h i +
  sos1 a b c d e f g h i +
  sos2 a b c d e f g h i +
  sos3 a b c d e f g h i +
  sos4 a b c d e f g h i +
  sos5 a b c d e f g h i +
  sos6 a b c d e f g h i +
  sos7 a b c d e f g h i +
  sos8 a b c d e f g h i +
  sos9 a b c d e f g h i +
  sos10 a b c d e f g h i +
  sos11 a b c d e f g h i

private theorem pair0_0 [CommRing R] (a b c d e f g h i : R) :
    ((y00 a b c d e f g h i) * (y11 a b c d e f g h i) + (y01 a b c d e f g h i) * (y10 a b c d e f g h i)) =
    (a * ((a * ((2)))) + b * ((b * ((-2)) + c * ((-4)))) + c * ((c * ((-2)))) + d * ((d * ((-2)) + g * ((-4)))) + e * ((e * ((2)) + f * ((4)) + h * ((4)) + i * ((4)))) + f * ((f * ((2)) + h * ((4)) + i * ((4)))) + g * ((g * ((-2)))) + h * ((h * ((2)) + i * ((4)))) + i * ((i * ((2))))) := by
    unfold y00 y01 y10 y11
    ring

private theorem pair0_1 [CommRing R] (a b c d e f g h i : R) :
    ((y22 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y32 a b c d e f g h i)) =
    (a * ((a * ((2)))) + b * ((b * ((-2)) + c * ((4)))) + c * ((c * ((-2)))) + d * ((d * ((-2)) + g * ((4)))) + e * ((e * ((2)) + f * ((-4)) + h * ((-4)) + i * ((4)))) + f * ((f * ((2)) + h * ((4)) + i * ((-4)))) + g * ((g * ((-2)))) + h * ((h * ((2)) + i * ((-4)))) + i * ((i * ((2))))) := by
    unfold y22 y23 y32 y33
    ring

private theorem pairprod0 [CommRing R] (a b c d e f g h i : R) :
    ((y00 a b c d e f g h i) * (y11 a b c d e f g h i) + (y01 a b c d e f g h i) * (y10 a b c d e f g h i)) * ((y22 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y32 a b c d e f g h i)) =
    (a * ((a * ((a * ((a * ((4)))) + b * ((b * ((-8)))) + c * ((c * ((-8)))) + d * ((d * ((-8)))) + e * ((e * ((8)) + i * ((16)))) + f * ((f * ((8)) + h * ((16)))) + g * ((g * ((-8)))) + h * ((h * ((8)))) + i * ((i * ((8)))))))) + b * ((b * ((b * ((b * ((4)))) + c * ((c * ((-8)))) + d * ((d * ((8)))) + e * ((e * ((-8)) + i * ((-16)))) + f * ((f * ((-8)) + h * ((-16)))) + g * ((g * ((8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + c * ((d * ((g * ((-32)))) + e * ((f * ((32)) + h * ((32)))) + f * ((i * ((32)))) + h * ((i * ((32)))))))) + c * ((c * ((c * ((c * ((4)))) + d * ((d * ((8)))) + e * ((e * ((-8)) + i * ((-16)))) + f * ((f * ((-8)) + h * ((-16)))) + g * ((g * ((8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))))) + d * ((d * ((d * ((d * ((4)))) + e * ((e * ((-8)) + i * ((-16)))) + f * ((f * ((-8)) + h * ((-16)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + e * ((f * ((g * ((32)))) + g * ((h * ((32)))))) + f * ((g * ((i * ((32)))))) + g * ((h * ((i * ((32)))))))) + e * ((e * ((e * ((e * ((4)) + i * ((16)))) + f * ((f * ((-8)) + h * ((-16)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((24)))))) + f * ((f * ((i * ((-16)))) + h * ((i * ((-32)))))) + g * ((g * ((i * ((-16)))))) + h * ((h * ((i * ((-16)))))) + i * ((i * ((i * ((16)))))))) + f * ((f * ((f * ((f * ((4)) + h * ((16)))) + g * ((g * ((-8)))) + h * ((h * ((24)))) + i * ((i * ((-8)))))) + g * ((g * ((h * ((-16)))))) + h * ((h * ((h * ((16)))) + i * ((i * ((-16)))))))) + g * ((g * ((g * ((g * ((4)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))))) + h * ((h * ((h * ((h * ((4)))) + i * ((i * ((-8)))))))) + i * ((i * ((i * ((i * ((4))))))))) := by
    rw [pair0_0, pair0_1]
    ring

private theorem pair1_0 [CommRing R] (a b c d e f g h i : R) :
    ((y00 a b c d e f g h i) * (y12 a b c d e f g h i) + (y02 a b c d e f g h i) * (y10 a b c d e f g h i)) =
    (a * ((a * ((-2)) + c * ((-4)))) + b * ((b * ((2)))) + c * ((c * ((-2)))) + d * ((d * ((2)) + f * ((4)) + g * ((4)) + i * ((4)))) + e * ((e * ((-2)) + h * ((-4)))) + f * ((f * ((2)) + g * ((4)) + i * ((4)))) + g * ((g * ((2)) + i * ((4)))) + h * ((h * ((-2)))) + i * ((i * ((2))))) := by
    unfold y00 y02 y10 y12
    ring

private theorem pair1_1 [CommRing R] (a b c d e f g h i : R) :
    ((y21 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y31 a b c d e f g h i)) =
    (a * ((a * ((-2)) + c * ((4)))) + b * ((b * ((2)))) + c * ((c * ((-2)))) + d * ((d * ((2)) + f * ((-4)) + g * ((-4)) + i * ((4)))) + e * ((e * ((-2)) + h * ((4)))) + f * ((f * ((2)) + g * ((4)) + i * ((-4)))) + g * ((g * ((2)) + i * ((-4)))) + h * ((h * ((-2)))) + i * ((i * ((2))))) := by
    unfold y21 y23 y31 y33
    ring

private theorem pairprod1 [CommRing R] (a b c d e f g h i : R) :
    ((y00 a b c d e f g h i) * (y12 a b c d e f g h i) + (y02 a b c d e f g h i) * (y10 a b c d e f g h i)) * ((y21 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y31 a b c d e f g h i)) =
    (a * ((a * ((a * ((a * ((4)))) + b * ((b * ((-8)))) + c * ((c * ((-8)))) + d * ((d * ((-8)) + i * ((-16)))) + e * ((e * ((8)))) + f * ((f * ((-8)) + g * ((-16)))) + g * ((g * ((-8)))) + h * ((h * ((8)))) + i * ((i * ((-8)))))) + c * ((d * ((f * ((32)) + g * ((32)))) + e * ((h * ((-32)))) + f * ((i * ((32)))) + g * ((i * ((32)))))))) + b * ((b * ((b * ((b * ((4)))) + c * ((c * ((-8)))) + d * ((d * ((8)) + i * ((16)))) + e * ((e * ((-8)))) + f * ((f * ((8)) + g * ((16)))) + g * ((g * ((8)))) + h * ((h * ((-8)))) + i * ((i * ((8)))))))) + c * ((c * ((c * ((c * ((4)))) + d * ((d * ((-8)) + i * ((-16)))) + e * ((e * ((8)))) + f * ((f * ((-8)) + g * ((-16)))) + g * ((g * ((-8)))) + h * ((h * ((8)))) + i * ((i * ((-8)))))))) + d * ((d * ((d * ((d * ((4)) + i * ((16)))) + e * ((e * ((-8)))) + f * ((f * ((-8)) + g * ((-16)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((24)))))) + e * ((e * ((i * ((-16)))) + f * ((h * ((32)))) + g * ((h * ((32)))))) + f * ((f * ((i * ((-16)))) + g * ((i * ((-32)))))) + g * ((g * ((i * ((-16)))))) + h * ((h * ((i * ((-16)))))) + i * ((i * ((i * ((16)))))))) + e * ((e * ((e * ((e * ((4)))) + f * ((f * ((-8)) + g * ((-16)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + f * ((h * ((i * ((32)))))) + g * ((h * ((i * ((32)))))))) + f * ((f * ((f * ((f * ((4)) + g * ((16)))) + g * ((g * ((24)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + g * ((g * ((g * ((16)))) + h * ((h * ((-16)))) + i * ((i * ((-16)))))))) + g * ((g * ((g * ((g * ((4)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))))) + h * ((h * ((h * ((h * ((4)))) + i * ((i * ((-8)))))))) + i * ((i * ((i * ((i * ((4))))))))) := by
    rw [pair1_0, pair1_1]
    ring

private theorem pair2_0 [CommRing R] (a b c d e f g h i : R) :
    ((y00 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y10 a b c d e f g h i)) =
    (a * ((a * ((-2)) + b * ((-4)))) + b * ((b * ((-2)))) + c * ((c * ((2)))) + d * ((d * ((2)) + e * ((4)) + g * ((4)) + h * ((4)))) + e * ((e * ((2)) + g * ((4)) + h * ((4)))) + f * ((f * ((-2)) + i * ((-4)))) + g * ((g * ((2)) + h * ((4)))) + h * ((h * ((2)))) + i * ((i * ((-2))))) := by
    unfold y00 y03 y10 y13
    ring

private theorem pair2_1 [CommRing R] (a b c d e f g h i : R) :
    ((y21 a b c d e f g h i) * (y32 a b c d e f g h i) + (y22 a b c d e f g h i) * (y31 a b c d e f g h i)) =
    (a * ((a * ((-2)) + b * ((4)))) + b * ((b * ((-2)))) + c * ((c * ((2)))) + d * ((d * ((2)) + e * ((-4)) + g * ((-4)) + h * ((4)))) + e * ((e * ((2)) + g * ((4)) + h * ((-4)))) + f * ((f * ((-2)) + i * ((4)))) + g * ((g * ((2)) + h * ((-4)))) + h * ((h * ((2)))) + i * ((i * ((-2))))) := by
    unfold y21 y22 y31 y32
    ring

private theorem pairprod2 [CommRing R] (a b c d e f g h i : R) :
    ((y00 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y10 a b c d e f g h i)) * ((y21 a b c d e f g h i) * (y32 a b c d e f g h i) + (y22 a b c d e f g h i) * (y31 a b c d e f g h i)) =
    (a * ((a * ((a * ((a * ((4)))) + b * ((b * ((-8)))) + c * ((c * ((-8)))) + d * ((d * ((-8)) + h * ((-16)))) + e * ((e * ((-8)) + g * ((-16)))) + f * ((f * ((8)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((8)))))) + b * ((d * ((e * ((32)) + g * ((32)))) + e * ((h * ((32)))) + f * ((i * ((-32)))) + g * ((h * ((32)))))))) + b * ((b * ((b * ((b * ((4)))) + c * ((c * ((-8)))) + d * ((d * ((-8)) + h * ((-16)))) + e * ((e * ((-8)) + g * ((-16)))) + f * ((f * ((8)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((8)))))))) + c * ((c * ((c * ((c * ((4)))) + d * ((d * ((8)) + h * ((16)))) + e * ((e * ((8)) + g * ((16)))) + f * ((f * ((-8)))) + g * ((g * ((8)))) + h * ((h * ((8)))) + i * ((i * ((-8)))))))) + d * ((d * ((d * ((d * ((4)) + h * ((16)))) + e * ((e * ((-8)) + g * ((-16)))) + f * ((f * ((-8)))) + g * ((g * ((-8)))) + h * ((h * ((24)))) + i * ((i * ((-8)))))) + e * ((e * ((h * ((-16)))) + f * ((i * ((32)))) + g * ((h * ((-32)))))) + f * ((f * ((h * ((-16)))) + g * ((i * ((32)))))) + g * ((g * ((h * ((-16)))))) + h * ((h * ((h * ((16)))) + i * ((i * ((-16)))))))) + e * ((e * ((e * ((e * ((4)) + g * ((16)))) + f * ((f * ((-8)))) + g * ((g * ((24)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + f * ((f * ((g * ((-16)))) + h * ((i * ((32)))))) + g * ((g * ((g * ((16)))) + h * ((h * ((-16)))) + i * ((i * ((-16)))))))) + f * ((f * ((f * ((f * ((4)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + g * ((h * ((i * ((32)))))))) + g * ((g * ((g * ((g * ((4)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))))) + h * ((h * ((h * ((h * ((4)))) + i * ((i * ((-8)))))))) + i * ((i * ((i * ((i * ((4))))))))) := by
    rw [pair2_0, pair2_1]
    ring

private theorem pair3_0 [CommRing R] (a b c d e f g h i : R) :
    ((y01 a b c d e f g h i) * (y12 a b c d e f g h i) + (y02 a b c d e f g h i) * (y11 a b c d e f g h i)) =
    (a * ((a * ((-2)) + b * ((4)))) + b * ((b * ((-2)))) + c * ((c * ((2)))) + d * ((d * ((2)) + e * ((-4)) + g * ((4)) + h * ((-4)))) + e * ((e * ((2)) + g * ((-4)) + h * ((4)))) + f * ((f * ((-2)) + i * ((-4)))) + g * ((g * ((2)) + h * ((-4)))) + h * ((h * ((2)))) + i * ((i * ((-2))))) := by
    unfold y01 y02 y11 y12
    ring

private theorem pair3_1 [CommRing R] (a b c d e f g h i : R) :
    ((y20 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y30 a b c d e f g h i)) =
    (a * ((a * ((-2)) + b * ((-4)))) + b * ((b * ((-2)))) + c * ((c * ((2)))) + d * ((d * ((2)) + e * ((4)) + g * ((-4)) + h * ((-4)))) + e * ((e * ((2)) + g * ((-4)) + h * ((-4)))) + f * ((f * ((-2)) + i * ((4)))) + g * ((g * ((2)) + h * ((4)))) + h * ((h * ((2)))) + i * ((i * ((-2))))) := by
    unfold y20 y23 y30 y33
    ring

private theorem pairprod3 [CommRing R] (a b c d e f g h i : R) :
    ((y01 a b c d e f g h i) * (y12 a b c d e f g h i) + (y02 a b c d e f g h i) * (y11 a b c d e f g h i)) * ((y20 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y30 a b c d e f g h i)) =
    (a * ((a * ((a * ((a * ((4)))) + b * ((b * ((-8)))) + c * ((c * ((-8)))) + d * ((d * ((-8)) + h * ((16)))) + e * ((e * ((-8)) + g * ((16)))) + f * ((f * ((8)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((8)))))) + b * ((d * ((e * ((32)) + g * ((-32)))) + e * ((h * ((-32)))) + f * ((i * ((32)))) + g * ((h * ((32)))))))) + b * ((b * ((b * ((b * ((4)))) + c * ((c * ((-8)))) + d * ((d * ((-8)) + h * ((16)))) + e * ((e * ((-8)) + g * ((16)))) + f * ((f * ((8)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((8)))))))) + c * ((c * ((c * ((c * ((4)))) + d * ((d * ((8)) + h * ((-16)))) + e * ((e * ((8)) + g * ((-16)))) + f * ((f * ((-8)))) + g * ((g * ((8)))) + h * ((h * ((8)))) + i * ((i * ((-8)))))))) + d * ((d * ((d * ((d * ((4)) + h * ((-16)))) + e * ((e * ((-8)) + g * ((16)))) + f * ((f * ((-8)))) + g * ((g * ((-8)))) + h * ((h * ((24)))) + i * ((i * ((-8)))))) + e * ((e * ((h * ((16)))) + f * ((i * ((-32)))) + g * ((h * ((-32)))))) + f * ((f * ((h * ((16)))) + g * ((i * ((32)))))) + g * ((g * ((h * ((16)))))) + h * ((h * ((h * ((-16)))) + i * ((i * ((16)))))))) + e * ((e * ((e * ((e * ((4)) + g * ((-16)))) + f * ((f * ((-8)))) + g * ((g * ((24)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + f * ((f * ((g * ((16)))) + h * ((i * ((32)))))) + g * ((g * ((g * ((-16)))) + h * ((h * ((16)))) + i * ((i * ((16)))))))) + f * ((f * ((f * ((f * ((4)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + g * ((h * ((i * ((-32)))))))) + g * ((g * ((g * ((g * ((4)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))))) + h * ((h * ((h * ((h * ((4)))) + i * ((i * ((-8)))))))) + i * ((i * ((i * ((i * ((4))))))))) := by
    rw [pair3_0, pair3_1]
    ring

private theorem pair4_0 [CommRing R] (a b c d e f g h i : R) :
    ((y01 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y11 a b c d e f g h i)) =
    (a * ((a * ((-2)) + c * ((4)))) + b * ((b * ((2)))) + c * ((c * ((-2)))) + d * ((d * ((2)) + f * ((-4)) + g * ((4)) + i * ((-4)))) + e * ((e * ((-2)) + h * ((-4)))) + f * ((f * ((2)) + g * ((-4)) + i * ((4)))) + g * ((g * ((2)) + i * ((-4)))) + h * ((h * ((-2)))) + i * ((i * ((2))))) := by
    unfold y01 y03 y11 y13
    ring

private theorem pair4_1 [CommRing R] (a b c d e f g h i : R) :
    ((y20 a b c d e f g h i) * (y32 a b c d e f g h i) + (y22 a b c d e f g h i) * (y30 a b c d e f g h i)) =
    (a * ((a * ((-2)) + c * ((-4)))) + b * ((b * ((2)))) + c * ((c * ((-2)))) + d * ((d * ((2)) + f * ((4)) + g * ((-4)) + i * ((-4)))) + e * ((e * ((-2)) + h * ((4)))) + f * ((f * ((2)) + g * ((-4)) + i * ((-4)))) + g * ((g * ((2)) + i * ((4)))) + h * ((h * ((-2)))) + i * ((i * ((2))))) := by
    unfold y20 y22 y30 y32
    ring

private theorem pairprod4 [CommRing R] (a b c d e f g h i : R) :
    ((y01 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y11 a b c d e f g h i)) * ((y20 a b c d e f g h i) * (y32 a b c d e f g h i) + (y22 a b c d e f g h i) * (y30 a b c d e f g h i)) =
    (a * ((a * ((a * ((a * ((4)))) + b * ((b * ((-8)))) + c * ((c * ((-8)))) + d * ((d * ((-8)) + i * ((16)))) + e * ((e * ((8)))) + f * ((f * ((-8)) + g * ((16)))) + g * ((g * ((-8)))) + h * ((h * ((8)))) + i * ((i * ((-8)))))) + c * ((d * ((f * ((32)) + g * ((-32)))) + e * ((h * ((32)))) + f * ((i * ((-32)))) + g * ((i * ((32)))))))) + b * ((b * ((b * ((b * ((4)))) + c * ((c * ((-8)))) + d * ((d * ((8)) + i * ((-16)))) + e * ((e * ((-8)))) + f * ((f * ((8)) + g * ((-16)))) + g * ((g * ((8)))) + h * ((h * ((-8)))) + i * ((i * ((8)))))))) + c * ((c * ((c * ((c * ((4)))) + d * ((d * ((-8)) + i * ((16)))) + e * ((e * ((8)))) + f * ((f * ((-8)) + g * ((16)))) + g * ((g * ((-8)))) + h * ((h * ((8)))) + i * ((i * ((-8)))))))) + d * ((d * ((d * ((d * ((4)) + i * ((-16)))) + e * ((e * ((-8)))) + f * ((f * ((-8)) + g * ((16)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((24)))))) + e * ((e * ((i * ((16)))) + f * ((h * ((-32)))) + g * ((h * ((32)))))) + f * ((f * ((i * ((16)))) + g * ((i * ((-32)))))) + g * ((g * ((i * ((16)))))) + h * ((h * ((i * ((16)))))) + i * ((i * ((i * ((-16)))))))) + e * ((e * ((e * ((e * ((4)))) + f * ((f * ((-8)) + g * ((16)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + f * ((h * ((i * ((32)))))) + g * ((h * ((i * ((-32)))))))) + f * ((f * ((f * ((f * ((4)) + g * ((-16)))) + g * ((g * ((24)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + g * ((g * ((g * ((-16)))) + h * ((h * ((16)))) + i * ((i * ((16)))))))) + g * ((g * ((g * ((g * ((4)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))))) + h * ((h * ((h * ((h * ((4)))) + i * ((i * ((-8)))))))) + i * ((i * ((i * ((i * ((4))))))))) := by
    rw [pair4_0, pair4_1]
    ring

private theorem pair5_0 [CommRing R] (a b c d e f g h i : R) :
    ((y02 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y12 a b c d e f g h i)) =
    (a * ((a * ((2)))) + b * ((b * ((-2)) + c * ((4)))) + c * ((c * ((-2)))) + d * ((d * ((-2)) + g * ((-4)))) + e * ((e * ((2)) + f * ((-4)) + h * ((4)) + i * ((-4)))) + f * ((f * ((2)) + h * ((-4)) + i * ((4)))) + g * ((g * ((-2)))) + h * ((h * ((2)) + i * ((-4)))) + i * ((i * ((2))))) := by
    unfold y02 y03 y12 y13
    ring

private theorem pair5_1 [CommRing R] (a b c d e f g h i : R) :
    ((y20 a b c d e f g h i) * (y31 a b c d e f g h i) + (y21 a b c d e f g h i) * (y30 a b c d e f g h i)) =
    (a * ((a * ((2)))) + b * ((b * ((-2)) + c * ((-4)))) + c * ((c * ((-2)))) + d * ((d * ((-2)) + g * ((4)))) + e * ((e * ((2)) + f * ((4)) + h * ((-4)) + i * ((-4)))) + f * ((f * ((2)) + h * ((-4)) + i * ((-4)))) + g * ((g * ((-2)))) + h * ((h * ((2)) + i * ((4)))) + i * ((i * ((2))))) := by
    unfold y20 y21 y30 y31
    ring

private theorem pairprod5 [CommRing R] (a b c d e f g h i : R) :
    ((y02 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y12 a b c d e f g h i)) * ((y20 a b c d e f g h i) * (y31 a b c d e f g h i) + (y21 a b c d e f g h i) * (y30 a b c d e f g h i)) =
    (a * ((a * ((a * ((a * ((4)))) + b * ((b * ((-8)))) + c * ((c * ((-8)))) + d * ((d * ((-8)))) + e * ((e * ((8)) + i * ((-16)))) + f * ((f * ((8)) + h * ((-16)))) + g * ((g * ((-8)))) + h * ((h * ((8)))) + i * ((i * ((8)))))))) + b * ((b * ((b * ((b * ((4)))) + c * ((c * ((-8)))) + d * ((d * ((8)))) + e * ((e * ((-8)) + i * ((16)))) + f * ((f * ((-8)) + h * ((16)))) + g * ((g * ((8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + c * ((d * ((g * ((32)))) + e * ((f * ((32)) + h * ((-32)))) + f * ((i * ((-32)))) + h * ((i * ((32)))))))) + c * ((c * ((c * ((c * ((4)))) + d * ((d * ((8)))) + e * ((e * ((-8)) + i * ((16)))) + f * ((f * ((-8)) + h * ((16)))) + g * ((g * ((8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))))) + d * ((d * ((d * ((d * ((4)))) + e * ((e * ((-8)) + i * ((16)))) + f * ((f * ((-8)) + h * ((16)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))) + e * ((f * ((g * ((-32)))) + g * ((h * ((32)))))) + f * ((g * ((i * ((32)))))) + g * ((h * ((i * ((-32)))))))) + e * ((e * ((e * ((e * ((4)) + i * ((-16)))) + f * ((f * ((-8)) + h * ((16)))) + g * ((g * ((-8)))) + h * ((h * ((-8)))) + i * ((i * ((24)))))) + f * ((f * ((i * ((16)))) + h * ((i * ((-32)))))) + g * ((g * ((i * ((16)))))) + h * ((h * ((i * ((16)))))) + i * ((i * ((i * ((-16)))))))) + f * ((f * ((f * ((f * ((4)) + h * ((-16)))) + g * ((g * ((-8)))) + h * ((h * ((24)))) + i * ((i * ((-8)))))) + g * ((g * ((h * ((16)))))) + h * ((h * ((h * ((-16)))) + i * ((i * ((16)))))))) + g * ((g * ((g * ((g * ((4)))) + h * ((h * ((-8)))) + i * ((i * ((-8)))))))) + h * ((h * ((h * ((h * ((4)))) + i * ((i * ((-8)))))))) + i * ((i * ((i * ((i * ((4))))))))) := by
    rw [pair5_0, pair5_1]
    ring

private theorem pexp [CommRing R] (a b c d e f g h i : R) :
    permanentY a b c d e f g h i =
    (a * ((a * ((a * ((a * ((24)))) + b * ((b * ((-48)))) + c * ((c * ((-48)))) + d * ((d * ((-48)))) + e * ((e * ((16)))) + f * ((f * ((16)))) + g * ((g * ((-48)))) + h * ((h * ((16)))) + i * ((i * ((16)))))) + b * ((d * ((e * ((64)))) + g * ((h * ((64)))))) + c * ((d * ((f * ((64)))) + g * ((i * ((64)))))))) + b * ((b * ((b * ((b * ((24)))) + c * ((c * ((-48)))) + d * ((d * ((16)))) + e * ((e * ((-48)))) + f * ((f * ((16)))) + g * ((g * ((16)))) + h * ((h * ((-48)))) + i * ((i * ((16)))))) + c * ((e * ((f * ((64)))) + h * ((i * ((64)))))))) + c * ((c * ((c * ((c * ((24)))) + d * ((d * ((16)))) + e * ((e * ((16)))) + f * ((f * ((-48)))) + g * ((g * ((16)))) + h * ((h * ((16)))) + i * ((i * ((-48)))))))) + d * ((d * ((d * ((d * ((24)))) + e * ((e * ((-48)))) + f * ((f * ((-48)))) + g * ((g * ((-48)))) + h * ((h * ((16)))) + i * ((i * ((16)))))) + e * ((g * ((h * ((64)))))) + f * ((g * ((i * ((64)))))))) + e * ((e * ((e * ((e * ((24)))) + f * ((f * ((-48)))) + g * ((g * ((16)))) + h * ((h * ((-48)))) + i * ((i * ((16)))))) + f * ((h * ((i * ((64)))))))) + f * ((f * ((f * ((f * ((24)))) + g * ((g * ((16)))) + h * ((h * ((16)))) + i * ((i * ((-48)))))))) + g * ((g * ((g * ((g * ((24)))) + h * ((h * ((-48)))) + i * ((i * ((-48)))))))) + h * ((h * ((h * ((h * ((24)))) + i * ((i * ((-48)))))))) + i * ((i * ((i * ((i * ((24))))))))) := by
    calc
      _ = ((y00 a b c d e f g h i) * (y11 a b c d e f g h i) + (y01 a b c d e f g h i) * (y10 a b c d e f g h i)) * ((y22 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y32 a b c d e f g h i)) +
          ((y00 a b c d e f g h i) * (y12 a b c d e f g h i) + (y02 a b c d e f g h i) * (y10 a b c d e f g h i)) * ((y21 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y31 a b c d e f g h i)) +
          ((y00 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y10 a b c d e f g h i)) * ((y21 a b c d e f g h i) * (y32 a b c d e f g h i) + (y22 a b c d e f g h i) * (y31 a b c d e f g h i)) +
          ((y01 a b c d e f g h i) * (y12 a b c d e f g h i) + (y02 a b c d e f g h i) * (y11 a b c d e f g h i)) * ((y20 a b c d e f g h i) * (y33 a b c d e f g h i) + (y23 a b c d e f g h i) * (y30 a b c d e f g h i)) +
          ((y01 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y11 a b c d e f g h i)) * ((y20 a b c d e f g h i) * (y32 a b c d e f g h i) + (y22 a b c d e f g h i) * (y30 a b c d e f g h i)) +
          ((y02 a b c d e f g h i) * (y13 a b c d e f g h i) + (y03 a b c d e f g h i) * (y12 a b c d e f g h i)) * ((y20 a b c d e f g h i) * (y31 a b c d e f g h i) + (y21 a b c d e f g h i) * (y30 a b c d e f g h i)) := by unfold permanentY; ring
      _ = _ := by rw [pairprod0, pairprod1, pairprod2, pairprod3, pairprod4, pairprod5]; ring

private theorem sexp0 [CommRing R] (a b c d e f g h i : R) :
    sos0 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((a * ((a * ((14616)))) + b * ((b * ((-10080)))) + c * ((c * ((-10080)))) + d * ((d * ((-10080)))) + e * ((e * ((10080)))) + f * ((f * ((10080)))) + g * ((g * ((-10080)))) + h * ((h * ((10080)))) + i * ((i * ((10080)))))) + b * ((d * ((e * ((13584)))) + g * ((h * ((13584)))))) + c * ((d * ((f * ((13584)))) + g * ((i * ((13584)))))))) + b * ((b * ((b * ((b * ((6984)))) + c * ((c * ((-3888)))) + d * ((d * ((5040)))) + e * ((e * ((-13968)))) + f * ((f * ((3888)))) + g * ((g * ((5040)))) + h * ((h * ((-13968)))) + i * ((i * ((3888)))))))) + c * ((c * ((c * ((c * ((6984)))) + d * ((d * ((5040)))) + e * ((e * ((3888)))) + f * ((f * ((-13968)))) + g * ((g * ((5040)))) + h * ((h * ((3888)))) + i * ((i * ((-13968)))))))) + d * ((d * ((d * ((d * ((11592)))) + e * ((e * ((-13968)))) + f * ((f * ((-13968)))) + g * ((g * ((-13104)))) + h * ((h * ((3888)))) + i * ((i * ((3888)))))))) + e * ((e * ((e * ((e * ((19656)))) + f * ((f * ((-3696)))) + g * ((g * ((3888)))) + h * ((h * ((9360)))) + i * ((i * ((27600)))))) + f * ((h * ((i * ((22560)))))))) + f * ((f * ((f * ((f * ((15816)))) + g * ((g * ((3888)))) + h * ((h * ((8880)))) + i * ((i * ((-2016)))))))) + g * ((g * ((g * ((g * ((11592)))) + h * ((h * ((-13968)))) + i * ((i * ((-13968)))))))) + h * ((h * ((h * ((h * ((15816)))) + i * ((i * ((-3696)))))))) + i * ((i * ((i * ((i * ((15816)))))))))) + b * ((b * ((b * ((d * ((e * ((-2256)))) + g * ((h * ((-2256)))))) + c * ((d * ((f * ((-2256)))) + g * ((i * ((-2256)))))))) + c * ((c * ((d * ((e * ((-2256)))) + g * ((h * ((-2256)))))))) + d * ((d * ((d * ((e * ((2352)))) + g * ((h * ((-6864)))))) + e * ((e * ((e * ((9936)))) + f * ((f * ((2256)))) + g * ((g * ((-6864)))) + h * ((h * ((28368)))) + i * ((i * ((2256)))))) + f * ((h * ((i * ((-3360)))))))) + e * ((e * ((g * ((h * ((28368)))))) + f * ((g * ((i * ((-3360)))))))) + f * ((f * ((g * ((h * ((2256)))))))) + g * ((g * ((g * ((h * ((2352)))))) + h * ((h * ((h * ((2256)))) + i * ((i * ((2256)))))))))) + c * ((c * ((c * ((d * ((f * ((-2256)))) + g * ((i * ((-2256)))))))) + d * ((d * ((d * ((f * ((2352)))) + g * ((i * ((-6864)))))) + e * ((e * ((f * ((2256)))) + h * ((i * ((-3360)))))) + f * ((f * ((f * ((2256)))) + g * ((g * ((-6864)))) + h * ((h * ((2256)))) + i * ((i * ((5616)))))))) + e * ((e * ((g * ((i * ((2256)))))) + f * ((g * ((h * ((-3360)))))))) + f * ((f * ((g * ((i * ((5616)))))))) + g * ((g * ((g * ((i * ((2352)))))) + h * ((h * ((i * ((2256)))))) + i * ((i * ((i * ((2256)))))))))))) + b * ((b * ((d * ((d * ((e * ((e * ((10656)))) + h * ((h * ((13056)))))) + e * ((g * ((h * ((35136)))))))) + e * ((e * ((g * ((g * ((13056)))))))) + g * ((g * ((h * ((h * ((6816)))))))))) + c * ((d * ((d * ((e * ((f * ((13632)))) + h * ((i * ((-3360)))))) + e * ((g * ((i * ((5664)))))) + f * ((g * ((h * ((5664)))))))) + e * ((f * ((g * ((g * ((-3360)))))))) + g * ((g * ((h * ((i * ((13632)))))))))))) + c * ((c * ((d * ((d * ((f * ((f * ((6816)))) + i * ((i * ((1680)))))) + f * ((g * ((i * ((12384)))))))) + f * ((f * ((g * ((g * ((1680)))))))) + g * ((g * ((i * ((i * ((6816))))))))))))) := by
    unfold sos0
    ring

private theorem spos0 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos0 a b c d e f g h i := by unfold sos0; positivity

private theorem sexp1 [CommRing R] (a b c d e f g h i : R) :
    sos1 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((b * ((b * ((2520)))))) + b * ((d * ((e * ((-2256)))) + g * ((h * ((-2256)))))))) + b * ((b * ((b * ((b * ((-5472)))) + c * ((c * ((-4176)))) + d * ((d * ((-5040)))) + e * ((e * ((5040)))) + f * ((f * ((-5040)))) + g * ((g * ((-5040)))) + h * ((h * ((5040)))) + i * ((i * ((-5040)))))) + c * ((e * ((f * ((-2256)))) + h * ((i * ((-2256)))))))) + c * ((c * ((c * ((c * ((4608)))))))) + d * ((d * ((e * ((e * ((9504)))))) + e * ((g * ((h * ((11328)))))))) + e * ((e * ((f * ((f * ((13056)))))) + f * ((h * ((i * ((-3360)))))))) + f * ((f * ((f * ((f * ((3840)))) + h * ((h * ((18720)))) + i * ((i * ((11376)))))))) + g * ((g * ((h * ((h * ((5664)))))))) + h * ((h * ((i * ((i * ((1680)))))))))) + b * ((b * ((b * ((d * ((e * ((18192)))) + g * ((h * ((18192)))))) + c * ((d * ((f * ((-4608)))) + g * ((i * ((-4608)))))))) + c * ((c * ((d * ((e * ((-6864)))) + g * ((h * ((-6864)))))))) + d * ((d * ((d * ((e * ((9936)))) + g * ((h * ((2256)))))) + e * ((e * ((e * ((-2256)))) + f * ((f * ((28368)))) + g * ((g * ((2256)))) + h * ((h * ((-2256)))) + i * ((i * ((2256)))))) + f * ((h * ((i * ((-3360)))))))) + e * ((e * ((g * ((h * ((-2256)))))) + f * ((g * ((i * ((-3360)))))))) + f * ((f * ((g * ((h * ((2256)))))))) + g * ((g * ((g * ((h * ((2256)))))) + h * ((h * ((h * ((-2256)))) + i * ((i * ((5616)))))))))) + c * ((c * ((c * ((d * ((f * ((4608)))) + g * ((i * ((4608)))))))) + d * ((e * ((e * ((f * ((37440)))) + h * ((i * ((7968)))))) + f * ((f * ((f * ((7680)))) + i * ((i * ((22752)))))))) + e * ((f * ((g * ((h * ((7968)))))))) + f * ((f * ((g * ((i * ((22752)))))))) + g * ((h * ((h * ((i * ((14688)))))))))))) + b * ((b * ((b * ((b * ((b * ((b * ((14616)))) + c * ((c * ((-10080)))) + d * ((d * ((10080)))) + e * ((e * ((-10080)))) + f * ((f * ((10080)))) + g * ((g * ((10080)))) + h * ((h * ((-10080)))) + i * ((i * ((10080)))))) + c * ((e * ((f * ((13584)))) + h * ((i * ((13584)))))))) + c * ((c * ((c * ((c * ((2520)))) + d * ((d * ((-5040)))) + e * ((e * ((5040)))) + f * ((f * ((-5040)))) + g * ((g * ((-5040)))) + h * ((h * ((5040)))) + i * ((i * ((-5040)))))))) + d * ((d * ((d * ((d * ((6360)))) + e * ((e * ((-3888)))) + f * ((f * ((18096)))) + g * ((g * ((5040)))) + h * ((h * ((-5040)))) + i * ((i * ((36720)))))) + e * ((g * ((h * ((2304)))))) + f * ((g * ((i * ((22560)))))))) + e * ((e * ((e * ((e * ((2520)))) + f * ((f * ((-5040)))) + g * ((g * ((-5040)))) + h * ((h * ((5040)))) + i * ((i * ((-5040)))))))) + f * ((f * ((f * ((f * ((2520)))) + g * ((g * ((18000)))) + h * ((h * ((-5040)))) + i * ((i * ((5040)))))))) + g * ((g * ((g * ((g * ((2520)))) + h * ((h * ((-3888)))) + i * ((i * ((6720)))))))) + h * ((h * ((h * ((h * ((2520)))) + i * ((i * ((-5040)))))))) + i * ((i * ((i * ((i * ((2520)))))))))) + c * ((c * ((c * ((e * ((f * ((-2256)))) + h * ((i * ((-2256)))))))) + d * ((d * ((e * ((f * ((26064)))) + h * ((i * ((2256)))))) + e * ((g * ((i * ((-5664)))))) + f * ((g * ((h * ((-5664)))))))) + e * ((e * ((e * ((f * ((-2256)))) + h * ((i * ((-2256)))))) + f * ((f * ((f * ((2256)))) + g * ((g * ((2256)))) + h * ((h * ((-2256)))) + i * ((i * ((2256)))))))) + f * ((f * ((h * ((i * ((2256)))))))) + g * ((g * ((h * ((i * ((3312)))))))) + h * ((h * ((h * ((i * ((-2256)))))) + i * ((i * ((i * ((2256)))))))))))) + c * ((c * ((d * ((d * ((e * ((e * ((13056)))) + f * ((f * ((4992)))) + i * ((i * ((11376)))))) + e * ((g * ((h * ((-3360)))))) + f * ((g * ((i * ((25056)))))))) + e * ((e * ((f * ((f * ((5664)))))) + f * ((h * ((i * ((11328)))))))) + f * ((f * ((g * ((g * ((11376)))))))) + g * ((g * ((h * ((h * ((1680)))) + i * ((i * ((1152)))))))) + h * ((h * ((i * ((i * ((5664))))))))))))) := by
    unfold sos1
    ring

private theorem spos1 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos1 a b c d e f g h i := by unfold sos1; positivity

private theorem sexp2 [CommRing R] (a b c d e f g h i : R) :
    sos2 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((b * ((b * ((9072)))))) + b * ((d * ((e * ((4608)))) + g * ((h * ((4608)))))))) + b * ((b * ((c * ((c * ((-18144)))) + d * ((d * ((-8928)))) + f * ((f * ((8928)))) + g * ((g * ((-8928)))) + i * ((i * ((8928)))))) + c * ((e * ((f * ((-4608)))) + h * ((i * ((-4608)))))))) + d * ((d * ((e * ((e * ((2304)))) + f * ((f * ((3840)))) + h * ((h * ((13056)))))) + e * ((g * ((h * ((26112)))))))) + e * ((e * ((g * ((g * ((13056)))))))) + g * ((g * ((h * ((h * ((2304)))))))))) + b * ((c * ((c * ((d * ((e * ((-4608)))) + g * ((h * ((-4608)))))))) + d * ((d * ((g * ((h * ((26112)))))) + e * ((e * ((e * ((4608)))) + g * ((g * ((26112)))) + h * ((h * ((-4608)))))) + f * ((h * ((i * ((-3360)))))))) + e * ((e * ((g * ((h * ((-4608)))))) + f * ((g * ((i * ((-3360)))))))) + g * ((h * ((h * ((h * ((4608)))))))))) + c * ((d * ((d * ((d * ((f * ((7680)))))) + e * ((h * ((i * ((-7968)))))) + f * ((h * ((h * ((-3360)))))))) + e * ((e * ((g * ((i * ((-3360)))))) + f * ((g * ((h * ((-7968)))))))))))) + b * ((b * ((c * ((c * ((c * ((c * ((9072)))) + d * ((d * ((8928)))) + f * ((f * ((-8928)))) + g * ((g * ((8928)))) + i * ((i * ((-8928)))))))) + d * ((d * ((d * ((d * ((13296)))) + e * ((e * ((-8928)))) + f * ((f * ((-8736)))) + g * ((g * ((4320)))) + h * ((h * ((8928)))) + i * ((i * ((-9120)))))) + f * ((g * ((i * ((-3360)))))))) + e * ((e * ((e * ((e * ((9072)))) + f * ((f * ((-8928)))) + g * ((g * ((8928)))) + h * ((h * ((-18144)))) + i * ((i * ((8928)))))))) + f * ((f * ((f * ((f * ((17136)))) + g * ((g * ((9600)))) + h * ((h * ((8928)))) + i * ((i * ((4320)))))))) + g * ((g * ((g * ((g * ((13296)))) + h * ((h * ((-8928)))) + i * ((i * ((-8736)))))))) + h * ((h * ((h * ((h * ((9072)))) + i * ((i * ((-8928)))))))) + i * ((i * ((i * ((i * ((13296)))))))))) + c * ((c * ((c * ((e * ((f * ((4608)))) + h * ((i * ((4608)))))))) + d * ((e * ((g * ((i * ((-3360)))))) + f * ((g * ((h * ((-3360)))))))) + e * ((e * ((e * ((f * ((4608)))) + h * ((i * ((-4608)))))) + f * ((f * ((f * ((7680)))) + h * ((h * ((-4608)))) + i * ((i * ((26112)))))))) + f * ((f * ((h * ((i * ((26112)))))))) + h * ((h * ((h * ((i * ((4608)))))))))))) + c * ((c * ((d * ((d * ((d * ((d * ((3840)))) + h * ((h * ((18720)))))))) + e * ((e * ((f * ((f * ((6144)))) + i * ((i * ((13056)))))) + f * ((h * ((i * ((26112)))))))) + f * ((f * ((h * ((h * ((13056)))))))) + h * ((h * ((i * ((i * ((2304))))))))))))) := by
    unfold sos2
    ring

private theorem spos2 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos2 a b c d e f g h i := by unfold sos2; positivity

private theorem sexp3 [CommRing R] (a b c d e f g h i : R) :
    sos3 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((c * ((c * ((11592)))))) + c * ((d * ((f * ((2352)))) + g * ((i * ((2352)))))))) + b * ((b * ((c * ((c * ((-13104)))))) + c * ((e * ((f * ((-6864)))) + h * ((i * ((-6864)))))))) + c * ((c * ((c * ((c * ((-10080)))) + d * ((d * ((-13968)))) + e * ((e * ((3888)))) + f * ((f * ((5040)))) + g * ((g * ((-13968)))) + h * ((h * ((3888)))) + i * ((i * ((5040)))))))) + d * ((d * ((f * ((f * ((7968)))) + i * ((i * ((13056)))))) + f * ((g * ((i * ((37440)))))))) + f * ((f * ((g * ((g * ((13056)))))))) + g * ((g * ((i * ((i * ((7968)))))))))) + b * ((b * ((c * ((d * ((f * ((-6864)))) + g * ((i * ((-6864)))))))) + d * ((e * ((f * ((f * ((11328)))) + i * ((i * ((-3360)))))) + f * ((h * ((i * ((3360)))))))) + e * ((f * ((g * ((i * ((3360)))))))) + f * ((f * ((g * ((h * ((-3360)))))))) + g * ((h * ((i * ((i * ((11328)))))))))) + c * ((c * ((c * ((d * ((f * ((13584)))) + g * ((i * ((13584)))))))) + d * ((d * ((d * ((f * ((2256)))) + g * ((i * ((28368)))))) + e * ((e * ((f * ((2256)))) + h * ((i * ((-3360)))))) + f * ((f * ((f * ((2352)))) + g * ((g * ((28368)))) + h * ((h * ((2256)))) + i * ((i * ((-6864)))))))) + e * ((e * ((g * ((i * ((2256)))))) + f * ((g * ((h * ((-3360)))))))) + f * ((f * ((g * ((i * ((-6864)))))))) + g * ((g * ((g * ((i * ((2256)))))) + h * ((h * ((i * ((2256)))))) + i * ((i * ((i * ((2352)))))))))))) + b * ((b * ((b * ((b * ((c * ((c * ((11592)))))) + c * ((e * ((f * ((2352)))) + h * ((i * ((2352)))))))) + c * ((c * ((c * ((c * ((-10080)))) + d * ((d * ((3888)))) + e * ((e * ((-13968)))) + f * ((f * ((5040)))) + g * ((g * ((3888)))) + h * ((h * ((-13968)))) + i * ((i * ((5040)))))))) + e * ((e * ((f * ((f * ((11808)))) + i * ((i * ((1680)))))) + f * ((h * ((i * ((14688)))))))) + f * ((f * ((h * ((h * ((1680)))))))) + h * ((h * ((i * ((i * ((7968)))))))))) + c * ((c * ((c * ((e * ((f * ((13584)))) + h * ((i * ((13584)))))))) + d * ((d * ((e * ((f * ((2256)))) + h * ((i * ((2256)))))) + e * ((g * ((i * ((-3360)))))) + f * ((g * ((h * ((-3360)))))))) + e * ((e * ((e * ((f * ((9936)))) + h * ((i * ((5616)))))) + f * ((f * ((f * ((2352)))) + g * ((g * ((2256)))) + h * ((h * ((5616)))) + i * ((i * ((-6864)))))))) + f * ((f * ((h * ((i * ((-6864)))))))) + g * ((g * ((h * ((i * ((2256)))))))) + h * ((h * ((h * ((i * ((2256)))))) + i * ((i * ((i * ((2352)))))))))))) + c * ((c * ((c * ((c * ((c * ((c * ((14616)))) + d * ((d * ((10080)))) + e * ((e * ((10080)))) + f * ((f * ((-10080)))) + g * ((g * ((10080)))) + h * ((h * ((10080)))) + i * ((i * ((-10080)))))))) + d * ((d * ((d * ((d * ((15816)))) + e * ((e * ((-3696)))) + f * ((f * ((-13968)))) + g * ((g * ((9360)))) + h * ((h * ((8880)))) + i * ((i * ((3888)))))) + e * ((g * ((h * ((22560)))))))) + e * ((e * ((e * ((e * ((19656)))) + f * ((f * ((-13968)))) + g * ((g * ((8880)))) + h * ((h * ((-2016)))) + i * ((i * ((3888)))))))) + f * ((f * ((f * ((f * ((11592)))) + g * ((g * ((3888)))) + h * ((h * ((3888)))) + i * ((i * ((-13104)))))))) + g * ((g * ((g * ((g * ((15816)))) + h * ((h * ((-3696)))) + i * ((i * ((-13968)))))))) + h * ((h * ((h * ((h * ((15816)))) + i * ((i * ((-13968)))))))) + i * ((i * ((i * ((i * ((11592))))))))))))) := by
    unfold sos3
    ring

private theorem spos3 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos3 a b c d e f g h i := by unfold sos3; positivity

private theorem sexp4 [CommRing R] (a b c d e f g h i : R) :
    sos4 a b c d e f g h i =
    (a * ((a * ((b * ((b * ((e * ((e * ((8376)))))) + c * ((e * ((f * ((9072)))))))) + c * ((c * ((f * ((f * ((4536)))))))) + g * ((g * ((h * ((h * ((3840)))) + i * ((i * ((3840)))))))) + h * ((h * ((h * ((h * ((3840)))) + i * ((i * ((11376)))))))) + i * ((i * ((i * ((i * ((3840)))))))))) + b * ((b * ((b * ((d * ((e * ((7680)))))))) + d * ((d * ((d * ((e * ((9072)))))))) + e * ((e * ((g * ((h * ((9072)))))) + f * ((g * ((i * ((9072)))))))) + g * ((g * ((g * ((h * ((7680)))))) + h * ((h * ((h * ((7680)))) + i * ((i * ((22752)))))))))) + c * ((d * ((d * ((d * ((f * ((9072)))))))) + e * ((f * ((g * ((h * ((9072)))))))) + f * ((f * ((g * ((i * ((9072)))))))) + g * ((g * ((g * ((i * ((7680)))))) + h * ((h * ((i * ((22752)))))) + i * ((i * ((i * ((7680)))))))))))) + b * ((b * ((b * ((b * ((d * ((d * ((3840)))))))) + d * ((d * ((i * ((i * ((12960)))))))) + e * ((e * ((i * ((i * ((11376)))))) + f * ((h * ((i * ((22752)))))))) + f * ((f * ((h * ((h * ((11376)))))))) + g * ((g * ((g * ((g * ((3840)))) + h * ((h * ((3840)))) + i * ((i * ((11376)))))))) + h * ((h * ((i * ((i * ((3840)))))))) + i * ((i * ((i * ((i * ((3840)))))))))) + c * ((d * ((d * ((h * ((i * ((25920)))))))) + e * ((e * ((h * ((i * ((22752)))))) + f * ((h * ((h * ((22752)))))))) + g * ((g * ((h * ((i * ((22752)))))))) + h * ((h * ((h * ((i * ((7680)))))) + i * ((i * ((i * ((7680)))))))))))) + c * ((c * ((d * ((d * ((h * ((h * ((12960)))))))) + e * ((e * ((g * ((g * ((18720)))) + h * ((h * ((11376)))))))) + g * ((g * ((g * ((g * ((3840)))) + h * ((h * ((11376)))) + i * ((i * ((3840)))))))) + h * ((h * ((h * ((h * ((3840)))) + i * ((i * ((3840)))))))))))) + d * ((d * ((d * ((d * ((d * ((d * ((4536)))))) + e * ((g * ((h * ((9072)))))) + f * ((g * ((i * ((9072)))))))))))) + e * ((e * ((g * ((g * ((h * ((h * ((4536)))))))))) + f * ((g * ((g * ((h * ((i * ((9072)))))))))))) + f * ((f * ((g * ((g * ((i * ((i * ((4536))))))))))))) := by
    unfold sos4
    ring

private theorem spos4 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos4 a b c d e f g h i := by unfold sos4; positivity

private theorem sexp5 [CommRing R] (a b c d e f g h i : R) :
    sos5 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((d * ((d * ((11592)))) + e * ((e * ((3840)))))) + b * ((d * ((e * ((10032)))))) + c * ((d * ((f * ((2352)))))))) + b * ((b * ((d * ((d * ((-10128)))) + e * ((e * ((3432)))) + f * ((f * ((13056)))))) + c * ((e * ((f * ((28368)))))))) + c * ((c * ((d * ((d * ((-13968)))) + e * ((e * ((13056)))) + f * ((f * ((7272)))))))) + d * ((d * ((d * ((d * ((-10080)))) + e * ((e * ((5040)))) + f * ((f * ((5040)))) + g * ((g * ((-13104)))) + h * ((h * ((3888)))) + i * ((i * ((3888)))))) + e * ((g * ((h * ((-6864)))))) + f * ((g * ((i * ((-6864)))))))) + e * ((e * ((i * ((i * ((12960)))))))))) + b * ((b * ((b * ((d * ((e * ((2256)))))) + c * ((d * ((f * ((28368)))))))) + c * ((c * ((d * ((e * ((28368)))))))) + d * ((d * ((d * ((e * ((4512)))))) + e * ((e * ((e * ((2352)))) + f * ((f * ((-6864)))) + g * ((g * ((-6864)))) + h * ((h * ((2256)))) + i * ((i * ((2256)))))) + f * ((h * ((i * ((-3360)))))))) + e * ((e * ((g * ((h * ((2256)))))) + f * ((g * ((i * ((-5712)))))))) + f * ((f * ((g * ((h * ((-3360)))))))))) + c * ((c * ((c * ((d * ((f * ((9936)))))))) + d * ((d * ((d * ((f * ((4512)))))) + e * ((e * ((f * ((-6864)))) + h * ((i * ((-3360)))))) + f * ((f * ((f * ((2352)))) + g * ((g * ((-6864)))) + h * ((h * ((2256)))) + i * ((i * ((2256)))))))) + e * ((e * ((g * ((i * ((22560)))))) + f * ((g * ((h * ((-5712)))))))) + f * ((f * ((g * ((i * ((2256)))))))))))) + b * ((b * ((b * ((b * ((d * ((d * ((15816)))))))) + c * ((c * ((d * ((d * ((9360)))))))) + d * ((d * ((d * ((d * ((10080)))) + e * ((e * ((-13968)))) + f * ((f * ((3888)))) + g * ((g * ((3888)))) + h * ((h * ((-3696)))) + i * ((i * ((-4080)))))) + e * ((g * ((h * ((2256)))))) + f * ((g * ((i * ((2256)))))))))) + c * ((d * ((d * ((h * ((i * ((-3360)))))) + e * ((g * ((i * ((-3360)))))) + f * ((g * ((h * ((-3360)))))))))))) + c * ((c * ((c * ((c * ((d * ((d * ((19656)))))))) + d * ((d * ((d * ((d * ((10080)))) + e * ((e * ((3888)))) + f * ((f * ((-13968)))) + g * ((g * ((3888)))) + h * ((h * ((-4080)))) + i * ((i * ((-3696)))))) + e * ((g * ((h * ((2256)))))) + f * ((g * ((i * ((2256)))))))) + e * ((e * ((g * ((g * ((12960)))))))))))) + d * ((d * ((d * ((d * ((d * ((d * ((10080)))) + e * ((e * ((-10080)))) + f * ((f * ((-10080)))) + g * ((g * ((-10080)))) + h * ((h * ((10080)))) + i * ((i * ((10080)))))) + e * ((g * ((h * ((4512)))))) + f * ((g * ((i * ((4512)))))))) + e * ((e * ((e * ((e * ((11592)))) + f * ((f * ((-13104)))) + g * ((g * ((5040)))) + h * ((h * ((-13968)))) + i * ((i * ((3888)))))))) + f * ((f * ((f * ((f * ((11592)))) + g * ((g * ((5040)))) + h * ((h * ((3888)))) + i * ((i * ((-13968)))))))) + g * ((g * ((g * ((g * ((11592)))) + h * ((h * ((-13968)))) + i * ((i * ((-13968)))))))) + h * ((h * ((h * ((h * ((15816)))) + i * ((i * ((-2016)))))))) + i * ((i * ((i * ((i * ((15816)))))))))) + e * ((e * ((e * ((g * ((h * ((2352)))))) + f * ((g * ((i * ((-6864)))))))) + f * ((f * ((g * ((h * ((-6864)))))))) + g * ((g * ((g * ((h * ((2352)))))) + h * ((h * ((h * ((2256)))) + i * ((i * ((5616)))))))))) + f * ((f * ((f * ((g * ((i * ((2352)))))))) + g * ((g * ((g * ((i * ((2352)))))) + h * ((h * ((i * ((5616)))))) + i * ((i * ((i * ((2256)))))))))))) + e * ((e * ((g * ((g * ((h * ((h * ((3432)))) + i * ((i * ((1680)))))))))) + f * ((g * ((g * ((h * ((i * ((5616)))))))))))) + f * ((f * ((g * ((g * ((h * ((h * ((1680)))) + i * ((i * ((3432))))))))))))) := by
    unfold sos5
    ring

private theorem spos5 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos5 a b c d e f g h i := by unfold sos5; positivity

private theorem sexp6 [CommRing R] (a b c d e f g h i : R) :
    sos6 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((e * ((e * ((15816)))) + f * ((f * ((3840)))))) + b * ((d * ((e * ((2256)))))) + c * ((d * ((f * ((7680)))))))) + b * ((b * ((d * ((d * ((7968)))) + e * ((e * ((-13968)))))) + c * ((e * ((f * ((2256)))))))) + c * ((c * ((d * ((d * ((8376)))) + e * ((e * ((-3696)))))))) + d * ((d * ((e * ((e * ((-13968)))))) + e * ((g * ((h * ((2256)))))))) + e * ((e * ((e * ((e * ((10080)))) + f * ((f * ((3888)))) + g * ((g * ((-3696)))) + h * ((h * ((3888)))) + i * ((i * ((-4080)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((h * ((h * ((12960)))))))))) + b * ((b * ((b * ((d * ((e * ((2352)))))) + c * ((d * ((f * ((11328)))))))) + c * ((c * ((d * ((e * ((11328)))))))) + d * ((d * ((d * ((e * ((2352)))) + g * ((h * ((11328)))))) + e * ((e * ((e * ((13584)))) + f * ((f * ((-6864)))) + g * ((g * ((2256)))) + h * ((h * ((-6864)))) + i * ((i * ((2256)))))) + f * ((h * ((i * ((6720)))))))) + f * ((f * ((g * ((h * ((25920)))))))))) + c * ((d * ((d * ((g * ((i * ((9072)))))) + e * ((h * ((i * ((9072)))))) + f * ((f * ((f * ((9072)))))))))))) + b * ((b * ((b * ((b * ((e * ((e * ((11592)))))) + c * ((e * ((f * ((2352)))))))) + c * ((c * ((e * ((e * ((-9432)))) + f * ((f * ((11808)))))))) + d * ((d * ((e * ((e * ((5040)))))) + e * ((g * ((h * ((-6864)))))))) + e * ((e * ((e * ((e * ((-10080)))) + f * ((f * ((5040)))) + g * ((g * ((3888)))) + h * ((h * ((-13104)))) + i * ((i * ((3888)))))) + f * ((h * ((i * ((-6864)))))))) + f * ((f * ((g * ((g * ((12960)))))))))) + c * ((c * ((c * ((e * ((f * ((9936)))))))) + d * ((d * ((e * ((f * ((-6864)))))) + e * ((g * ((i * ((9072)))))) + f * ((g * ((h * ((6720)))))))) + e * ((e * ((e * ((f * ((13584)))) + h * ((i * ((9072)))))) + f * ((f * ((f * ((11424)))) + g * ((g * ((2256)))) + h * ((h * ((-6864)))) + i * ((i * ((2256)))))))) + f * ((f * ((h * ((i * ((11328)))))))))))) + c * ((c * ((c * ((c * ((e * ((e * ((19656)))))))) + d * ((d * ((e * ((e * ((3888)))))) + e * ((g * ((h * ((2256)))))))) + e * ((e * ((e * ((e * ((10080)))) + f * ((f * ((-13968)))) + g * ((g * ((-4080)))) + h * ((h * ((3888)))) + i * ((i * ((-3696)))))) + f * ((h * ((i * ((2256)))))))))))) + d * ((d * ((d * ((d * ((e * ((e * ((11592)))))) + e * ((g * ((h * ((2352)))))))) + e * ((e * ((e * ((e * ((-10080)))) + f * ((f * ((-13104)))) + g * ((g * ((-13968)))) + h * ((h * ((5040)))) + i * ((i * ((3888)))))) + f * ((h * ((i * ((-6864)))))))) + g * ((g * ((h * ((h * ((7968)))) + i * ((i * ((4536)))))))))) + e * ((e * ((e * ((g * ((h * ((13584)))))))) + f * ((f * ((g * ((h * ((-6864)))))))) + g * ((g * ((g * ((h * ((2256)))))) + h * ((h * ((h * ((2352)))) + i * ((i * ((11328)))))))))) + f * ((f * ((f * ((g * ((i * ((9072)))))))) + g * ((h * ((h * ((i * ((11328)))))))))))) + e * ((e * ((e * ((e * ((e * ((e * ((14616)))) + f * ((f * ((-10080)))) + g * ((g * ((10080)))) + h * ((h * ((-10080)))) + i * ((i * ((10080)))))) + f * ((h * ((i * ((13584)))))))) + f * ((f * ((f * ((f * ((11592)))) + g * ((g * ((3888)))) + h * ((h * ((5040)))) + i * ((i * ((-13968)))))))) + g * ((g * ((g * ((g * ((15816)))) + h * ((h * ((-13968)))) + i * ((i * ((-3696)))))))) + h * ((h * ((h * ((h * ((11592)))) + i * ((i * ((-9432)))))))) + i * ((i * ((i * ((i * ((15816)))))))))) + f * ((f * ((f * ((h * ((i * ((11424)))))))) + g * ((g * ((h * ((i * ((2256)))))))) + h * ((h * ((h * ((i * ((2352)))))) + i * ((i * ((i * ((2256)))))))))))) + f * ((f * ((f * ((f * ((f * ((f * ((4536)))))))) + h * ((h * ((i * ((i * ((7968))))))))))))) := by
    unfold sos6
    ring

private theorem spos6 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos6 a b c d e f g h i := by unfold sos6; positivity

private theorem sexp7 [CommRing R] (a b c d e f g h i : R) :
    sos7 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((f * ((f * ((15816)))))) + c * ((d * ((f * ((2256)))))))) + b * ((b * ((f * ((f * ((-3696)))))) + c * ((e * ((f * ((2256)))))))) + c * ((c * ((d * ((d * ((3432)))) + f * ((f * ((-13968)))))))) + d * ((d * ((f * ((f * ((-13968)))))) + f * ((g * ((i * ((2256)))))))) + e * ((e * ((f * ((f * ((3888)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((f * ((f * ((10080)))) + g * ((g * ((-3696)))) + h * ((h * ((-4080)))) + i * ((i * ((3888)))))))))) + b * ((b * ((c * ((d * ((f * ((2256)))))))) + c * ((c * ((d * ((e * ((2256)))))))))) + c * ((c * ((c * ((d * ((f * ((2352)))))))) + d * ((d * ((d * ((f * ((2352)))) + g * ((i * ((2256)))))) + e * ((e * ((f * ((-6864)))) + h * ((i * ((-2352)))))) + f * ((f * ((f * ((4512)))) + g * ((g * ((2256)))) + h * ((h * ((2256)))) + i * ((i * ((-6864)))))))))))) + b * ((b * ((b * ((b * ((f * ((f * ((19656)))))) + c * ((e * ((f * ((9936)))))))) + c * ((c * ((e * ((e * ((7272)))) + f * ((f * ((-13968)))))))) + d * ((d * ((f * ((f * ((3888)))))) + f * ((g * ((i * ((2256)))))))) + e * ((e * ((f * ((f * ((-13968)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((f * ((f * ((10080)))) + g * ((g * ((-4080)))) + h * ((h * ((-3696)))) + i * ((i * ((3888)))))))))) + c * ((c * ((c * ((e * ((f * ((2352)))))))) + d * ((d * ((e * ((f * ((-6864)))))) + e * ((g * ((i * ((-2352)))))))) + e * ((e * ((e * ((f * ((2352)))) + h * ((i * ((2256)))))) + f * ((f * ((f * ((4512)))) + g * ((g * ((2256)))) + h * ((h * ((2256)))) + i * ((i * ((-6864)))))))))))) + c * ((c * ((c * ((c * ((f * ((f * ((11592)))))))) + d * ((d * ((f * ((f * ((5040)))))) + f * ((g * ((i * ((-6864)))))))) + e * ((e * ((f * ((f * ((5040)))))) + f * ((h * ((i * ((-6864)))))))) + f * ((f * ((f * ((f * ((-10080)))) + g * ((g * ((3888)))) + h * ((h * ((3888)))) + i * ((i * ((-13104)))))))))))) + d * ((d * ((d * ((d * ((f * ((f * ((11592)))))) + f * ((g * ((i * ((2352)))))))) + e * ((e * ((f * ((f * ((-13104)))))) + f * ((h * ((i * ((-6864)))))))) + f * ((f * ((f * ((f * ((-10080)))) + g * ((g * ((-13968)))) + h * ((h * ((3888)))) + i * ((i * ((5040)))))))) + g * ((g * ((h * ((h * ((3840)))) + i * ((i * ((3432)))))))) + h * ((h * ((h * ((h * ((3840)))) + i * ((i * ((11376)))))))) + i * ((i * ((i * ((i * ((3840)))))))))) + e * ((e * ((f * ((g * ((i * ((-6864)))))))) + g * ((g * ((g * ((h * ((7680)))))) + h * ((h * ((h * ((7680)))) + i * ((i * ((25008)))))))))) + f * ((f * ((f * ((g * ((i * ((4512)))))))) + g * ((g * ((g * ((i * ((2256)))))) + h * ((h * ((i * ((25008)))))) + i * ((i * ((i * ((10032)))))))))))) + e * ((e * ((e * ((e * ((f * ((f * ((11592)))))) + f * ((h * ((i * ((2352)))))))) + f * ((f * ((f * ((f * ((-10080)))) + g * ((g * ((3888)))) + h * ((h * ((-13968)))) + i * ((i * ((5040)))))))) + g * ((g * ((g * ((g * ((3840)))) + h * ((h * ((3840)))) + i * ((i * ((11376)))))))) + h * ((h * ((i * ((i * ((3432)))))))))) + f * ((f * ((f * ((h * ((i * ((4512)))))))) + g * ((g * ((h * ((i * ((25008)))))))) + h * ((h * ((h * ((i * ((2256)))))) + i * ((i * ((i * ((2352)))))))))))) + f * ((f * ((f * ((f * ((f * ((f * ((10080)))) + g * ((g * ((10080)))) + h * ((h * ((10080)))) + i * ((i * ((-10080)))))))) + g * ((g * ((g * ((g * ((15816)))) + h * ((h * ((7680)))) + i * ((i * ((-10128)))))))) + h * ((h * ((h * ((h * ((15816)))) + i * ((i * ((-13968)))))))) + i * ((i * ((i * ((i * ((11592))))))))))))) := by
    unfold sos7
    ring

private theorem spos7 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos7 a b c d e f g h i := by unfold sos7; positivity

private theorem sexp8 [CommRing R] (a b c d e f g h i : R) :
    sos8 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((g * ((g * ((11592)))))) + b * ((g * ((h * ((2352)))))) + c * ((g * ((i * ((2352)))))))) + b * ((b * ((g * ((g * ((-13968)))) + h * ((h * ((10656)))))) + c * ((h * ((i * ((13632)))))))) + c * ((c * ((g * ((g * ((-13968)))) + i * ((i * ((6816)))))))) + d * ((d * ((g * ((g * ((-13104)))))) + e * ((g * ((h * ((-6864)))))) + f * ((g * ((i * ((-6864)))))))) + e * ((e * ((g * ((g * ((3888)))))))) + f * ((f * ((g * ((g * ((3888)))))))) + g * ((g * ((g * ((g * ((-10080)))) + h * ((h * ((5040)))) + i * ((i * ((5040)))))))))) + b * ((b * ((b * ((g * ((h * ((9936)))))) + c * ((g * ((i * ((2256)))))))) + c * ((c * ((g * ((h * ((2256)))))))) + d * ((d * ((g * ((h * ((-6864)))))) + e * ((h * ((h * ((9024)))))) + f * ((h * ((i * ((9024)))))))) + e * ((e * ((g * ((h * ((2256)))))))) + f * ((f * ((g * ((h * ((2256)))))))) + g * ((g * ((g * ((h * ((13584)))))) + h * ((h * ((h * ((-2256)))) + i * ((i * ((-2256)))))))))) + c * ((c * ((c * ((g * ((i * ((2256)))))))) + d * ((d * ((g * ((i * ((-6864)))))) + e * ((h * ((i * ((9024)))))) + f * ((i * ((i * ((9024)))))))) + e * ((e * ((g * ((i * ((2256)))))))) + f * ((f * ((g * ((i * ((2256)))))))) + g * ((g * ((g * ((i * ((13584)))))) + h * ((h * ((i * ((-2256)))))) + i * ((i * ((i * ((-2256)))))))))))) + b * ((b * ((b * ((b * ((g * ((g * ((19656)))))))) + c * ((c * ((g * ((g * ((-3696)))))))) + d * ((d * ((g * ((g * ((3888)))))) + e * ((g * ((h * ((2256)))))) + f * ((g * ((i * ((2256)))))))) + e * ((e * ((g * ((g * ((-3696)))))))) + f * ((f * ((g * ((g * ((8880)))))))) + g * ((g * ((g * ((g * ((10080)))) + h * ((h * ((-13968)))) + i * ((i * ((3888)))))))))) + c * ((e * ((f * ((g * ((g * ((25920)))))))))))) + c * ((c * ((c * ((c * ((g * ((g * ((15816)))))))) + d * ((d * ((g * ((g * ((3888)))))) + e * ((g * ((h * ((2256)))))) + f * ((g * ((i * ((2256)))))))) + e * ((e * ((g * ((g * ((8880)))))))) + f * ((f * ((g * ((g * ((-3696)))))))) + g * ((g * ((g * ((g * ((10080)))) + h * ((h * ((3888)))) + i * ((i * ((-13968)))))))))))) + d * ((d * ((d * ((d * ((g * ((g * ((11592)))))) + e * ((g * ((h * ((2352)))))) + f * ((g * ((i * ((2352)))))))) + e * ((e * ((g * ((g * ((-13968)))) + h * ((h * ((6816)))))) + f * ((h * ((i * ((13632)))))))) + f * ((f * ((g * ((g * ((-13968)))) + i * ((i * ((6816)))))))) + g * ((g * ((g * ((g * ((-10080)))) + h * ((h * ((5040)))) + i * ((i * ((8880)))))))))) + e * ((e * ((e * ((g * ((h * ((2256)))))) + f * ((g * ((i * ((2256)))))))) + f * ((f * ((g * ((h * ((2256)))))))) + g * ((g * ((g * ((h * ((13584)))))) + h * ((h * ((h * ((-2256)))) + i * ((i * ((-2256)))))))))) + f * ((f * ((f * ((g * ((i * ((2256)))))))) + g * ((g * ((g * ((i * ((21264)))))) + h * ((h * ((i * ((-2256)))))) + i * ((i * ((i * ((-2256)))))))))))) + e * ((e * ((e * ((e * ((g * ((g * ((15816)))))))) + f * ((f * ((g * ((g * ((-3696)))))))) + g * ((g * ((g * ((g * ((10080)))) + h * ((h * ((-13968)))) + i * ((i * ((3888)))))))) + h * ((h * ((i * ((i * ((3840)))))))) + i * ((i * ((i * ((i * ((3840)))))))))) + f * ((h * ((h * ((h * ((i * ((7680)))))) + i * ((i * ((i * ((7680)))))))))))) + f * ((f * ((f * ((f * ((g * ((g * ((15816)))))))) + g * ((g * ((g * ((g * ((13920)))) + h * ((h * ((3888)))) + i * ((i * ((-13968)))))))) + h * ((h * ((h * ((h * ((3840)))) + i * ((i * ((3840)))))))))))) + g * ((g * ((g * ((g * ((g * ((g * ((14616)))) + h * ((h * ((-10080)))) + i * ((i * ((-10080)))))))) + h * ((h * ((h * ((h * ((6984)))) + i * ((i * ((-3888)))))))) + i * ((i * ((i * ((i * ((6984))))))))))))) := by
    unfold sos8
    ring

private theorem spos8 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos8 a b c d e f g h i := by unfold sos8; positivity

private theorem sexp9 [CommRing R] (a b c d e f g h i : R) :
    sos9 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((h * ((h * ((15192)))))) + b * ((g * ((h * ((9936)))))))) + b * ((b * ((g * ((g * ((10656)))) + h * ((h * ((-12816)))) + i * ((i * ((13056)))))) + c * ((h * ((i * ((26064)))))))) + c * ((c * ((h * ((h * ((18288)))) + i * ((i * ((4992)))))))) + d * ((d * ((h * ((h * ((-12624)))))) + e * ((g * ((h * ((2256)))))))) + e * ((e * ((h * ((h * ((3888)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((h * ((h * ((17808)))))))) + g * ((g * ((h * ((h * ((-5040)))))))) + h * ((h * ((h * ((h * ((10080)))) + i * ((i * ((-5040)))))))))) + b * ((b * ((b * ((g * ((h * ((2352)))))) + c * ((g * ((i * ((39744)))))))) + c * ((c * ((g * ((h * ((28368)))))))) + d * ((d * ((g * ((h * ((2256)))))) + e * ((g * ((g * ((9024)))) + h * ((h * ((2304)))) + i * ((i * ((-3360)))))) + f * ((h * ((i * ((-5664)))))))) + e * ((e * ((g * ((h * ((-6864)))))) + f * ((g * ((i * ((5664)))))))) + f * ((f * ((g * ((h * ((2256)))))))) + g * ((g * ((g * ((h * ((-2256)))))) + h * ((h * ((h * ((18192)))) + i * ((i * ((-6864)))))))))) + c * ((c * ((c * ((g * ((i * ((7680)))))))) + d * ((e * ((h * ((i * ((-5664)))))) + f * ((h * ((h * ((22560)))) + i * ((i * ((2304)))))))) + e * ((f * ((g * ((h * ((-3360)))))))) + g * ((h * ((h * ((i * ((-4608)))))) + i * ((i * ((i * ((4608)))))))))))) + b * ((b * ((b * ((b * ((h * ((h * ((11592)))))) + c * ((h * ((i * ((2352)))))))) + c * ((c * ((g * ((g * ((13056)))) + h * ((h * ((-13968)))) + i * ((i * ((6816)))))))) + d * ((d * ((h * ((h * ((3888)))))) + e * ((g * ((h * ((-6864)))))))) + e * ((e * ((h * ((h * ((-13104)))))) + f * ((h * ((i * ((-6864)))))))) + f * ((f * ((h * ((h * ((3888)))))))) + g * ((g * ((h * ((h * ((5040)))))))) + h * ((h * ((h * ((h * ((-10080)))) + i * ((i * ((5040)))))))))) + c * ((c * ((c * ((h * ((i * ((2256)))))))) + d * ((d * ((h * ((i * ((2256)))))) + e * ((g * ((i * ((5664)))))) + f * ((g * ((h * ((-3360)))))))) + e * ((e * ((h * ((i * ((-6864)))))) + f * ((g * ((g * ((-3360)))) + i * ((i * ((9024)))))))) + f * ((f * ((h * ((i * ((2256)))))))) + g * ((g * ((h * ((i * ((-2256)))))))) + h * ((h * ((h * ((i * ((13584)))))) + i * ((i * ((i * ((-2256)))))))))))) + c * ((c * ((c * ((c * ((g * ((g * ((3840)))) + h * ((h * ((11352)))))))) + d * ((d * ((h * ((h * ((17808)))))) + e * ((g * ((h * ((2256)))))))) + e * ((e * ((h * ((h * ((3888)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((h * ((h * ((-12624)))))))) + g * ((g * ((h * ((h * ((-5040)))))))) + h * ((h * ((h * ((h * ((10080)))) + i * ((i * ((-5040)))))))))))) + d * ((d * ((d * ((d * ((h * ((h * ((11352)))))) + e * ((g * ((h * ((2256)))))))) + e * ((e * ((g * ((g * ((6816)))) + h * ((h * ((-12816)))) + i * ((i * ((1680)))))) + f * ((h * ((i * ((3312)))))))) + f * ((f * ((h * ((h * ((6912)))) + i * ((i * ((1152)))))))) + g * ((g * ((h * ((h * ((-5040)))))))) + h * ((h * ((h * ((h * ((10080)))) + i * ((i * ((-5040)))))))))) + e * ((e * ((e * ((g * ((h * ((2352)))))) + f * ((g * ((i * ((16992)))))))) + f * ((f * ((g * ((h * ((5616)))))))) + g * ((g * ((g * ((h * ((-2256)))))) + h * ((h * ((h * ((18192)))) + i * ((i * ((-6864)))))))))) + f * ((g * ((h * ((h * ((i * ((-4608)))))) + i * ((i * ((i * ((4608)))))))))))) + e * ((e * ((e * ((e * ((h * ((h * ((11592)))))) + f * ((h * ((i * ((2352)))))))) + f * ((f * ((g * ((g * ((1680)))) + h * ((h * ((-13968)))) + i * ((i * ((6816)))))))) + g * ((g * ((h * ((h * ((5040)))))))) + h * ((h * ((h * ((h * ((-10080)))) + i * ((i * ((5040)))))))))) + f * ((f * ((f * ((h * ((i * ((2256)))))))) + g * ((g * ((h * ((i * ((-2256)))))))) + h * ((h * ((h * ((i * ((13584)))))) + i * ((i * ((i * ((-2256)))))))))))) + f * ((f * ((f * ((f * ((h * ((h * ((11352)))))))) + g * ((g * ((h * ((h * ((-5040)))))))) + h * ((h * ((h * ((h * ((10080)))) + i * ((i * ((-5040)))))))))))) + g * ((g * ((g * ((g * ((h * ((h * ((2520)))))))) + h * ((h * ((h * ((h * ((-5472)))) + i * ((i * ((-4176)))))))) + i * ((i * ((i * ((i * ((4608)))))))))))) + h * ((h * ((h * ((h * ((h * ((h * ((14616)))) + i * ((i * ((-10080)))))))) + i * ((i * ((i * ((i * ((2520))))))))))))) := by
    unfold sos9
    ring

private theorem spos9 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos9 a b c d e f g h i := by unfold sos9; positivity

private theorem sexp10 [CommRing R] (a b c d e f g h i : R) :
    sos10 a b c d e f g h i =
    (a * ((a * ((a * ((a * ((h * ((h * ((4464)))) + i * ((i * ((19656)))))) + c * ((g * ((i * ((9936)))))))) + b * ((b * ((g * ((g * ((1152)))) + i * ((i * ((-3696)))))) + c * ((h * ((i * ((2256)))))))) + c * ((c * ((g * ((g * ((10656)))) + h * ((h * ((-8928)))) + i * ((i * ((-13968)))))))) + d * ((d * ((h * ((h * ((8928)))) + i * ((i * ((-3696)))))) + f * ((g * ((i * ((2256)))))))) + e * ((e * ((i * ((i * ((8880)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((h * ((h * ((-8928)))) + i * ((i * ((3888)))))))) + g * ((g * ((h * ((h * ((-8928)))) + i * ((i * ((-13968)))))))) + h * ((h * ((i * ((i * ((12816)))))))) + i * ((i * ((i * ((i * ((10080)))))))))) + b * ((b * ((c * ((g * ((i * ((-48)))))))) + c * ((c * ((g * ((h * ((13632)))))))) + d * ((e * ((g * ((g * ((2304)))) + i * ((i * ((25920)))))))) + e * ((f * ((g * ((i * ((-2304)))))))) + g * ((g * ((g * ((h * ((4608)))))) + h * ((i * ((i * ((-4608)))))))))) + c * ((c * ((c * ((g * ((i * ((2352)))))))) + d * ((d * ((g * ((i * ((2256)))))) + f * ((g * ((g * ((9024)))))))) + e * ((e * ((g * ((i * ((2256)))))) + f * ((g * ((h * ((9024)))))))) + f * ((f * ((g * ((i * ((-6864)))))))) + g * ((g * ((g * ((i * ((-2256)))))) + h * ((h * ((i * ((-2256)))))) + i * ((i * ((i * ((13584)))))))))))) + b * ((b * ((b * ((b * ((i * ((i * ((15816)))))) + c * ((h * ((i * ((2256)))))))) + c * ((c * ((h * ((h * ((6816)))) + i * ((i * ((-8976)))))))) + d * ((d * ((i * ((i * ((8880)))))) + f * ((g * ((i * ((2256)))))))) + e * ((e * ((i * ((i * ((-3696)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((i * ((i * ((3888)))))))) + g * ((g * ((i * ((i * ((3888)))))))) + h * ((h * ((i * ((i * ((-13968)))))))) + i * ((i * ((i * ((i * ((10080)))))))))) + c * ((c * ((c * ((h * ((i * ((10032)))))))) + d * ((d * ((h * ((i * ((2256)))))) + e * ((g * ((i * ((-2304)))))) + f * ((g * ((h * ((9024)))))))) + e * ((e * ((h * ((i * ((2256)))))) + f * ((h * ((h * ((9024)))) + i * ((i * ((2304)))))))) + f * ((f * ((h * ((i * ((-6864)))))))) + g * ((g * ((h * ((i * ((-6864)))))))) + h * ((h * ((h * ((i * ((-2256)))))) + i * ((i * ((i * ((18192)))))))))))) + c * ((c * ((c * ((c * ((h * ((h * ((8304)))) + i * ((i * ((11592)))))))) + d * ((d * ((h * ((h * ((-8928)))) + i * ((i * ((3888)))))) + f * ((g * ((i * ((-6864)))))))) + e * ((e * ((i * ((i * ((3888)))))) + f * ((h * ((i * ((-6864)))))))) + f * ((f * ((h * ((h * ((8928)))) + i * ((i * ((-13104)))))))) + g * ((g * ((h * ((h * ((8928)))) + i * ((i * ((5040)))))))) + h * ((h * ((i * ((i * ((-3888)))))))) + i * ((i * ((i * ((i * ((-10080)))))))))))) + d * ((d * ((d * ((d * ((h * ((h * ((4464)))) + i * ((i * ((15816)))))) + f * ((g * ((i * ((2256)))))))) + e * ((e * ((g * ((g * ((1152)))) + i * ((i * ((-3696)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((g * ((g * ((6816)))) + h * ((h * ((-8928)))) + i * ((i * ((-13968)))))))) + g * ((g * ((h * ((h * ((-8928)))) + i * ((i * ((-13968)))))))) + h * ((h * ((i * ((i * ((12816)))))))) + i * ((i * ((i * ((i * ((10080)))))))))) + e * ((e * ((f * ((g * ((i * ((-48)))))))) + f * ((f * ((g * ((h * ((13632)))))))) + g * ((g * ((g * ((h * ((4608)))))) + h * ((i * ((i * ((-4608)))))))))) + f * ((f * ((f * ((g * ((i * ((2352)))))))) + g * ((g * ((g * ((i * ((-2256)))))) + h * ((h * ((i * ((-2256)))))) + i * ((i * ((i * ((13584)))))))))))) + e * ((e * ((e * ((e * ((i * ((i * ((15816)))))) + f * ((h * ((i * ((2256)))))))) + f * ((f * ((h * ((h * ((6816)))) + i * ((i * ((-12816)))))))) + g * ((g * ((i * ((i * ((3888)))))))) + h * ((h * ((i * ((i * ((-13968)))))))) + i * ((i * ((i * ((i * ((10080)))))))))) + f * ((f * ((f * ((h * ((i * ((2352)))))))) + g * ((g * ((h * ((i * ((-6864)))))))) + h * ((h * ((h * ((i * ((-2256)))))) + i * ((i * ((i * ((18192)))))))))))) + f * ((f * ((f * ((f * ((h * ((h * ((4464)))) + i * ((i * ((11592)))))))) + g * ((g * ((h * ((h * ((8928)))) + i * ((i * ((5040)))))))) + h * ((h * ((i * ((i * ((-3888)))))))) + i * ((i * ((i * ((i * ((-10080)))))))))))) + g * ((g * ((g * ((g * ((h * ((h * ((9072)))) + i * ((i * ((6984)))))))) + h * ((h * ((i * ((i * ((-22032)))))))) + i * ((i * ((i * ((i * ((-10080)))))))))))) + h * ((h * ((h * ((h * ((i * ((i * ((6984)))))))) + i * ((i * ((i * ((i * ((-1008)))))))))))) + i * ((i * ((i * ((i * ((i * ((i * ((14616))))))))))))) := by
    unfold sos10
    ring

private theorem spos10 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos10 a b c d e f g h i := by unfold sos10; positivity

private theorem sexp11 [CommRing R] (a b c d e f g h i : R) :
    sos11 a b c d e f g h i =
    (a * ((a * ((c * ((c * ((g * ((g * ((1152)))))))))) + b * ((c * ((c * ((g * ((h * ((-2304)))))))))) + c * ((d * ((f * ((g * ((g * ((2304)))))))) + e * ((f * ((g * ((h * ((-2304)))))))) + g * ((g * ((g * ((i * ((4608)))))) + h * ((h * ((i * ((-4608)))))))))))) + b * ((b * ((b * ((b * ((i * ((i * ((3840)))))) + c * ((h * ((i * ((7680)))))))) + c * ((c * ((h * ((h * ((4992)))))))))) + c * ((d * ((f * ((g * ((h * ((-2304)))))))) + e * ((f * ((h * ((h * ((2304)))))))) + g * ((g * ((h * ((i * ((-4608)))))))) + h * ((h * ((h * ((i * ((4608)))))))))))) + d * ((d * ((d * ((d * ((h * ((h * ((3840)))) + i * ((i * ((3840)))))) + e * ((g * ((h * ((7680)))))) + f * ((g * ((i * ((7680)))))))) + e * ((e * ((g * ((g * ((3840)))) + h * ((h * ((3840)))) + i * ((i * ((11376)))))) + f * ((h * ((i * ((22752)))))))) + f * ((f * ((g * ((g * ((4992)))) + h * ((h * ((11376)))) + i * ((i * ((3840)))))))))) + e * ((e * ((e * ((g * ((h * ((7680)))))) + f * ((g * ((i * ((22752)))))))) + f * ((f * ((g * ((h * ((20448)))))))))) + f * ((f * ((f * ((g * ((i * ((7680)))))))) + g * ((g * ((g * ((i * ((4608)))))) + h * ((h * ((i * ((-4608)))))))))))) + e * ((e * ((e * ((e * ((g * ((g * ((3840)))) + i * ((i * ((3840)))))) + f * ((h * ((i * ((7680)))))))) + f * ((f * ((g * ((g * ((11376)))) + h * ((h * ((4992)))) + i * ((i * ((3840)))))))))) + f * ((f * ((f * ((h * ((i * ((7680)))))))) + g * ((g * ((h * ((i * ((-4608)))))))) + h * ((h * ((h * ((i * ((4608)))))))))))) + f * ((f * ((f * ((f * ((g * ((g * ((3840)))) + h * ((h * ((3840)))))))))))) + g * ((g * ((g * ((g * ((i * ((i * ((4608)))))))) + h * ((h * ((i * ((i * ((-9216)))))))))))) + h * ((h * ((h * ((h * ((i * ((i * ((4608))))))))))))) := by
    unfold sos11
    ring

private theorem spos11 [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos11 a b c d e f g h i := by unfold sos11; positivity

theorem published_sos_identity [CommRing R] (a b c d e f g h i : R) :
    4032 * (L a b c d e f g h i)^3 + 441 * L a b c d e f g h i * permanentY a b c d e f g h i = sos a b c d e f g h i := by
  unfold sos L
  rw [pexp, sexp0, sexp1, sexp2, sexp3, sexp4, sexp5, sexp6, sexp7, sexp8, sexp9, sexp10, sexp11]
  ring

theorem sos_nonneg [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a b c d e f g h i : R) :
    0 ≤ sos a b c d e f g h i := by
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (spos0 a b c d e f g h i) (spos1 a b c d e f g h i)) (spos2 a b c d e f g h i)) (spos3 a b c d e f g h i)) (spos4 a b c d e f g h i)) (spos5 a b c d e f g h i)) (spos6 a b c d e f g h i)) (spos7 a b c d e f g h i)) (spos8 a b c d e f g h i)) (spos9 a b c d e f g h i)) (spos10 a b c d e f g h i)) (spos11 a b c d e f g h i))

theorem scalar_factor_lower_bound
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s V C P : R) (hs : 0 ≤ s)
    (hC : V ^ 2 ≤ V + 4 * C) (hP : -(V ^ 2) / 28 ≤ P) :
    (1 - 2 * s) * (V / 48 + (1 + 3 * s) * V ^ 2 / 168) ≤
      V / 16 + (1 + s) * C / 6 + (1 + s + s ^ 2) * P := by
  have h₁ : 0 ≤ (1 + s) / 24 := div_nonneg (by linarith) (by norm_num)
  have h₂ : 0 ≤ 1 + s + s ^ 2 := by positivity
  have h₃ := mul_nonneg h₁ (sub_nonneg.mpr hC)
  have h₄ := mul_nonneg h₂ (sub_nonneg.mpr hP)
  linarith only [h₃, h₄]

theorem scalar_permanent_gap
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s V C P : R) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hV : 0 ≤ V)
    (hC : V ^ 2 ≤ V + 4 * C) (hP : -(V ^ 2) / 28 ≤ P) :
    V * s ^ 2 / 16 + C * s ^ 3 / 6 + P * s ^ 4 ≤
      s * (V / 16 + C / 6 + P) := by
  have hfac : 0 ≤ 1 - 2 * s := by linarith
  have hfac' : 0 ≤ 1 - s := by linarith
  have inner : 0 ≤ V / 48 + (1 + 3 * s) * V ^ 2 / 168 := add_nonneg (div_nonneg hV (by norm_num)) (div_nonneg (mul_nonneg (by linarith) (sq_nonneg V)) (by norm_num))
  have h := (mul_nonneg hfac inner).trans (scalar_factor_lower_bound s V C P hs hC hP)
  have gap := mul_nonneg (mul_nonneg hs hfac') h
  linarith only [gap]

theorem quartic_certificate_bound
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c d e f g h i : R) :
    -(L a b c d e f g h i ^ 2) / 28 ≤ permanentY a b c d e f g h i / 256 := by
  let l := L a b c d e f g h i
  have hl : 0 ≤ l := by dsimp [l, L]; positivity
  have heq := published_sos_identity a b c d e f g h i
  have hpos := sos_nonneg a b c d e f g h i
  rw [← heq] at hpos
  by_cases hz : l = 0
  · have hs : 0 ≤ a^2 ∧ 0 ≤ b^2 ∧ 0 ≤ c^2 ∧ 0 ≤ d^2 ∧ 0 ≤ e^2 ∧
          0 ≤ f^2 ∧ 0 ≤ g^2 ∧ 0 ≤ h^2 ∧ 0 ≤ i^2 :=
      ⟨sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e,
        sq_nonneg f, sq_nonneg g, sq_nonneg h, sq_nonneg i⟩
    obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := hs
    have hz' : a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2 + i^2 = 0 := hz
    have z (x : R) (hx : 0 ≤ x^2) (hu : x^2 ≤ 0) : x = 0 :=
      pow_eq_zero (le_antisymm hu hx)
    have za : a = 0 := z a ha (by linarith)
    have zb : b = 0 := z b hb (by linarith)
    have zc : c = 0 := z c hc (by linarith)
    have zd : d = 0 := z d hd (by linarith)
    have ze : e = 0 := z e he (by linarith)
    have zf : f = 0 := z f hf (by linarith)
    have zg : g = 0 := z g hg (by linarith)
    have zh : h = 0 := z h hh (by linarith)
    have zi : i = 0 := z i hi (by linarith)
    simp [za,zb,zc,zd,ze,zf,zg,zh,zi,L,permanentY,
      y00,y01,y02,y03,y10,y11,y12,y13,y20,y21,y22,y23,y30,y31,y32,y33]
  · have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm hz)
    have hp : 0 ≤ l * (permanentY a b c d e f g h i / 256 + l^2 / 28) := by
      change 0 ≤ 4032 * l ^ 3 + 441 * l * permanentY a b c d e f g h i at hpos
      linarith only [hpos]
    have hp' := nonneg_of_mul_nonneg_right hp hl'
    change -(l^2) / 28 ≤ _
    linarith only [hp']

end LihWangOrderFour

#print axioms LihWangOrderFour.published_sos_identity
#print axioms LihWangOrderFour.sos_nonneg
#print axioms LihWangOrderFour.scalar_permanent_gap
#print axioms LihWangOrderFour.quartic_certificate_bound
