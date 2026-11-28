import LihWangSOS
import MatrixReduction

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace LihWangOrderFour

def ymm (a b c d e f g h i : ℝ) : Mat4 :=
  Matrix.of ![
    ![y00 a b c d e f g h i, y01 a b c d e f g h i, y02 a b c d e f g h i, y03 a b c d e f g h i],
    ![y10 a b c d e f g h i, y11 a b c d e f g h i, y12 a b c d e f g h i, y13 a b c d e f g h i],
    ![y20 a b c d e f g h i, y21 a b c d e f g h i, y22 a b c d e f g h i, y23 a b c d e f g h i],
    ![y30 a b c d e f g h i, y31 a b c d e f g h i, y32 a b c d e f g h i, y33 a b c d e f g h i]]

theorem ymm_permanent (a b c d e f g h i : ℝ) :
    (ymm a b c d e f g h i).permanent = permanentY a b c d e f g h i := by
  rw [permanent_as_list]
  simp only [knownCodes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change y00 a b c d e f g h i * (y11 a b c d e f g h i * (y22 a b c d e f g h i * (y33 a b c d e f g h i * 1))) + (y00 a b c d e f g h i * (y11 a b c d e f g h i * (y32 a b c d e f g h i * (y23 a b c d e f g h i * 1))) + (y00 a b c d e f g h i * (y21 a b c d e f g h i * (y12 a b c d e f g h i * (y33 a b c d e f g h i * 1))) + (y00 a b c d e f g h i * (y21 a b c d e f g h i * (y32 a b c d e f g h i * (y13 a b c d e f g h i * 1))) + (y00 a b c d e f g h i * (y31 a b c d e f g h i * (y12 a b c d e f g h i * (y23 a b c d e f g h i * 1))) + (y00 a b c d e f g h i * (y31 a b c d e f g h i * (y22 a b c d e f g h i * (y13 a b c d e f g h i * 1))) + (y10 a b c d e f g h i * (y01 a b c d e f g h i * (y22 a b c d e f g h i * (y33 a b c d e f g h i * 1))) + (y10 a b c d e f g h i * (y01 a b c d e f g h i * (y32 a b c d e f g h i * (y23 a b c d e f g h i * 1))) + (y10 a b c d e f g h i * (y21 a b c d e f g h i * (y02 a b c d e f g h i * (y33 a b c d e f g h i * 1))) + (y10 a b c d e f g h i * (y21 a b c d e f g h i * (y32 a b c d e f g h i * (y03 a b c d e f g h i * 1))) + (y10 a b c d e f g h i * (y31 a b c d e f g h i * (y02 a b c d e f g h i * (y23 a b c d e f g h i * 1))) + (y10 a b c d e f g h i * (y31 a b c d e f g h i * (y22 a b c d e f g h i * (y03 a b c d e f g h i * 1))) + (y20 a b c d e f g h i * (y01 a b c d e f g h i * (y12 a b c d e f g h i * (y33 a b c d e f g h i * 1))) + (y20 a b c d e f g h i * (y01 a b c d e f g h i * (y32 a b c d e f g h i * (y13 a b c d e f g h i * 1))) + (y20 a b c d e f g h i * (y11 a b c d e f g h i * (y02 a b c d e f g h i * (y33 a b c d e f g h i * 1))) + (y20 a b c d e f g h i * (y11 a b c d e f g h i * (y32 a b c d e f g h i * (y03 a b c d e f g h i * 1))) + (y20 a b c d e f g h i * (y31 a b c d e f g h i * (y02 a b c d e f g h i * (y13 a b c d e f g h i * 1))) + (y20 a b c d e f g h i * (y31 a b c d e f g h i * (y12 a b c d e f g h i * (y03 a b c d e f g h i * 1))) + (y30 a b c d e f g h i * (y01 a b c d e f g h i * (y12 a b c d e f g h i * (y23 a b c d e f g h i * 1))) + (y30 a b c d e f g h i * (y01 a b c d e f g h i * (y22 a b c d e f g h i * (y13 a b c d e f g h i * 1))) + (y30 a b c d e f g h i * (y11 a b c d e f g h i * (y02 a b c d e f g h i * (y23 a b c d e f g h i * 1))) + (y30 a b c d e f g h i * (y11 a b c d e f g h i * (y22 a b c d e f g h i * (y03 a b c d e f g h i * 1))) + (y30 a b c d e f g h i * (y21 a b c d e f g h i * (y02 a b c d e f g h i * (y13 a b c d e f g h i * 1))) + (y30 a b c d e f g h i * (y21 a b c d e f g h i * (y12 a b c d e f g h i * (y03 a b c d e f g h i * 1))) + 0))))))))))))))))))))))) = permanentY a b c d e f g h i
  unfold permanentY
  ring

theorem ymm_norm (a b c d e f g h i : ℝ) :
    16 * L a b c d e f g h i = V (ymm a b c d e f g h i) := by
  simp only [V, Fin.sum_univ_four]
  change 16 * L a b c d e f g h i = ((y00 a b c d e f g h i) ^ 2 + (y01 a b c d e f g h i) ^ 2 + (y02 a b c d e f g h i) ^ 2 + (y03 a b c d e f g h i) ^ 2) + ((y10 a b c d e f g h i) ^ 2 + (y11 a b c d e f g h i) ^ 2 + (y12 a b c d e f g h i) ^ 2 + (y13 a b c d e f g h i) ^ 2) + ((y20 a b c d e f g h i) ^ 2 + (y21 a b c d e f g h i) ^ 2 + (y22 a b c d e f g h i) ^ 2 + (y23 a b c d e f g h i) ^ 2) + ((y30 a b c d e f g h i) ^ 2 + (y31 a b c d e f g h i) ^ 2 + (y32 a b c d e f g h i) ^ 2 + (y33 a b c d e f g h i) ^ 2)
  unfold L y00 y01 y02 y03 y10 y11 y12 y13 y20 y21 y22 y23 y30 y31 y32 y33
  ring

def ta (H : Mat4) : ℝ := 1 * H 0 0 + 1 * H 0 1 + 1 * H 1 0 + 1 * H 1 1

def tb (H : Mat4) : ℝ := 1 * H 0 0 + 1 * H 0 2 + 1 * H 1 0 + 1 * H 1 2

def tc (H : Mat4) : ℝ := -1 * H 0 1 + -1 * H 0 2 + -1 * H 1 1 + -1 * H 1 2

def td (H : Mat4) : ℝ := 1 * H 0 0 + 1 * H 0 1 + 1 * H 2 0 + 1 * H 2 1

def te (H : Mat4) : ℝ := 1 * H 0 0 + 1 * H 0 2 + 1 * H 2 0 + 1 * H 2 2

def tf (H : Mat4) : ℝ := -1 * H 0 1 + -1 * H 0 2 + -1 * H 2 1 + -1 * H 2 2

def tg (H : Mat4) : ℝ := -1 * H 1 0 + -1 * H 1 1 + -1 * H 2 0 + -1 * H 2 1

def th (H : Mat4) : ℝ := -1 * H 1 0 + -1 * H 1 2 + -1 * H 2 0 + -1 * H 2 2

def ti (H : Mat4) : ℝ := 1 * H 1 1 + 1 * H 1 2 + 1 * H 2 1 + 1 * H 2 2

theorem y_centered (H : Mat4) (hH : centered H) :
    ymm (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = (4 : ℝ) • H := by
  rcases hH with ⟨hr,hc⟩
  have hr0 := hr 0
  have hc0 := hc 0
  have hr1 := hr 1
  have hc1 := hc 1
  have hr2 := hr 2
  have hc2 := hc 2
  have hr3 := hr 3
  have hc3 := hc 3

  simp only [Fin.sum_univ_four] at hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3
  apply Matrix.ext
  intro r c
  fin_cases r <;> fin_cases c
  · change y00 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 0 0
    unfold y00 ta tb tc td te tf tg th ti
    ring
  · change y01 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 0 1
    unfold y01 ta tb tc td te tf tg th ti
    ring
  · change y02 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 0 2
    unfold y02 ta tb tc td te tf tg th ti
    ring
  · change y03 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 0 3
    unfold y03 ta tb tc td te tf tg th ti
    ring_nf
    linarith only [hr0,hr1,hr2,hr3,hc0,hc1,hc2,hc3]
  · change y10 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 1 0
    unfold y10 ta tb tc td te tf tg th ti
    ring
  · change y11 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 1 1
    unfold y11 ta tb tc td te tf tg th ti
    ring
  · change y12 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 1 2
    unfold y12 ta tb tc td te tf tg th ti
    ring
  · change y13 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 1 3
    unfold y13 ta tb tc td te tf tg th ti
    ring_nf
    linarith only [hr0,hr1,hr2,hr3,hc0,hc1,hc2,hc3]
  · change y20 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 2 0
    unfold y20 ta tb tc td te tf tg th ti
    ring
  · change y21 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 2 1
    unfold y21 ta tb tc td te tf tg th ti
    ring
  · change y22 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 2 2
    unfold y22 ta tb tc td te tf tg th ti
    ring
  · change y23 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 2 3
    unfold y23 ta tb tc td te tf tg th ti
    ring_nf
    linarith only [hr0,hr1,hr2,hr3,hc0,hc1,hc2,hc3]
  · change y30 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 3 0
    unfold y30 ta tb tc td te tf tg th ti
    ring_nf
    linarith only [hr0,hr1,hr2,hr3,hc0,hc1,hc2,hc3]
  · change y31 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 3 1
    unfold y31 ta tb tc td te tf tg th ti
    ring_nf
    linarith only [hr0,hr1,hr2,hr3,hc0,hc1,hc2,hc3]
  · change y32 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 3 2
    unfold y32 ta tb tc td te tf tg th ti
    ring_nf
    linarith only [hr0,hr1,hr2,hr3,hc0,hc1,hc2,hc3]
  · change y33 (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = 4 * H 3 3
    unfold y33 ta tb tc td te tf tg th ti
    ring_nf
    linarith only [hr0,hr1,hr2,hr3,hc0,hc1,hc2,hc3]

theorem matrix_quartic_bound (H : Mat4) (hH : centered H) :
    -(V H)^2 / 28 ≤ H.permanent := by
  have hy := y_centered H hH
  have hp := ymm_permanent (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H)
  rw [hy, Matrix.permanent_smul] at hp
  norm_num [Fintype.card_fin] at hp
  have hn := ymm_norm (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H)
  rw [hy] at hn
  have hn' : V ((4 : ℝ) • H) = 16 * V H := by
    unfold V
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    norm_num
  rw [hn'] at hn
  have hL : L (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H) = V H := by linarith only [hn]
  have hq := quartic_certificate_bound (ta H) (tb H) (tc H) (td H) (te H) (tf H) (tg H) (th H) (ti H)
  rw [hL, ← hp] at hq
  linarith only [hq]


/-- The Lih–Wang permanent inequality for real doubly stochastic 4×4 matrices. -/
theorem lih_wang_order_four (A : Mat4) (hA : doublyStochastic A)
    (α : ℝ) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1) :
    (α • J + (1 - α) • A).permanent ≤
      α * J.permanent + (1 - α) * A.permanent :=
  lih_wang_order_four_of_quartic A hA matrix_quartic_bound α hα hα'

end LihWangOrderFour

#print axioms LihWangOrderFour.matrix_quartic_bound
#print axioms LihWangOrderFour.lih_wang_order_four
