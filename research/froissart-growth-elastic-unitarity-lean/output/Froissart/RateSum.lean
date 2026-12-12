module

public import Froissart.RateLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both feedback terms in the same physical norm

A fixed input and a difference of inputs use the same estimate. The
compact term is a full complex bank difference, so all four endpoints
and the gap between the two intervals are handled together.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Froissart.Rate

def sumCost : ℝ := feedbackCost + 40 * lowCost

theorem sumCost_nonneg : 0 ≤ sumCost :=
  add_nonneg feedbackCost_nonneg (mul_nonneg (by norm_num) lowCost_nonneg)

variable {f : ℝ → ℝ → ℝ} {M y v t u : ℝ}

theorem Spatial.sum_size (h : Spatial f M) (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    ‖sumValue f y t‖ ≤ sumCost * M := by
  unfold sumValue
  apply (norm_add_le _ _).trans
  apply (add_le_add (h.feedback_size hy ht) (h.low_size hy ht)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold sumCost; linarith [lowCost_nonneg]) h.nonneg

theorem Spatial.sum_space (h : Spatial f M) (hd : DelayedRows (weighted f) (144/7))
    (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) (hu : u ∈ Icc (4:ℝ) 18) :
    dist (sumValue f y t) (sumValue f y u) ≤ sumCost * M * |t-u| ^ eighth := by
  unfold sumValue
  apply (dist_add_add_le _ _ _ _).trans
  apply (add_le_add (h.feedback_space hy ht hu) (h.low_space hd hy ht hu)).trans
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by unfold sumCost; linarith [lowCost_nonneg]) h.nonneg) (by positivity)

theorem Spatial.sum_energy (h : Spatial f M) (he : LightQuarter f M)
    (hd : DelayedRows (weighted f) (144/7)) (hy : 4 ≤ y) (hv : y ≤ v)
    (ht : t ∈ Icc (4:ℝ) 18) :
    dist (sumValue f v t) (sumValue f y t) ≤ sumCost * M * log (v/y) ^ eighth := by
  unfold sumValue
  apply (dist_add_add_le _ _ _ _).trans
  exact (add_le_add (h.feedback_energy he hy hv ht)
    (h.low_energy hd hy hv ht)).trans_eq (by unfold sumCost; ring)

end Froissart.Rate
