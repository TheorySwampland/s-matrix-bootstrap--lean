module

public import Froissart.KernelOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of the rapidity estimate to the physical weight

The smaller compact coordinate q is placed on the integral difference.
The difference of the compensating prefactors is then estimated using the
other integral. The order of the actual output rapidities remains arbitrary.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Kernel

def transportCost (A : ℝ) :=
  A * allowance A * (32 + (216*(1+3*A) + 32) + 32*(3+3*A))

theorem transportCost_pos {A : ℝ} (ha : 0 < A) : 0 < transportCost A := by
  have h := allowance_pos ha.le
  unfold transportCost
  positivity

namespace Site

variable {A C B δ : ℝ} {s t : Site A B}

theorem Near.vary (h : Near s t δ) (ha : 1 ≤ A) (hc : ShapeBound C)
    (hl : t.l ≤ s.l) :
    s.pref * |s.val-t.val| ≤ allowance A * C * B * (216*(1+3*A)+32) * δ := by
  have hA : 0 ≤ A := by linarith
  have hE := allowance_pos hA
  have hB := s.packet.nonneg
  have hC := hc.pos
  have hδ := h.small.1
  have hh := hc.both s.power t.power s.q_mem t.q_mem s.packet t.packet
    (mul_nonneg hB hδ) h.input s.left t.left
  have hq : s.q*(|s.p-t.p|+|s.q-t.q|+√|s.left-t.left|) ≤ (1+3*A)*δ := by
    rw [mul_add]
    have h₀ := mul_le_of_le_one_left (show 0 ≤ |s.p-t.p|+|s.q-t.q| by positivity) s.q_le
    have hu := mul_le_mul_of_nonneg_left (show δ^2 ≤ δ by nlinarith [h.small.2]) hA
    linarith only [h₀,hu,h.params,h.translate ha hl]
  refine (mul_le_mul_of_nonneg_right (h.pref_min hA hl) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hE.le s.q_pos.le)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 216*allowance A*C*B by positivity)
  have h₂ := mul_le_mul_of_nonneg_left s.q_le (show 0 ≤ 32*allowance A*C*B*δ by positivity)
  change allowance A * s.q *
    (216*C*B*(|s.p-t.p| + |s.q-t.q| + √|s.left-t.left|) + 32*C*(B*δ)) ≤ _
  linarith only [h₁,h₂]

theorem Near.pref_change (h : Near s t δ) (ha : 1 ≤ A) (hl : t.l ≤ s.l) :
    |s.pref-t.pref| ≤ allowance A * (3+3*A) * δ * Kernel.cost t.left := by
  have hA : 0 ≤ A := by linarith
  have hδ := h.small.1
  have hE := allowance_pos hA
  have hK := cost_pos t.left
  have h₀ : s.pref ≤ allowance A * Kernel.cost t.left :=
    (h.pref_min hA hl).trans (mul_le_mul
      (mul_le_of_le_one_right hE.le s.q_le) (cost_mono (min_le_right _ _)) (cost_pos _).le hE.le)
  have h₁ : |Kernel.cost s.z - Kernel.cost t.z| * damp s.p s.l ≤
      3 * δ * (allowance A * Kernel.cost t.left) := by
    refine (mul_le_mul_of_nonneg_right h.cost (damp_pos _ _).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  have h₂ : 3*|s.q-t.q|+|s.p-t.p| ≤ 3*A*δ := by
    have hu := mul_le_mul_of_nonneg_left (show δ^2 ≤ δ by nlinarith [h.small.2]) hA
    linarith only [h.params,hu,abs_nonneg (s.p-t.p)]
  have h₃ := (damp_change s.power t.power.1 hA t.l_nonneg hl
    (by linarith [t.slide] : t.z ≤ t.left+t.l+A+1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hE.le) hK.le)
  rw [show s.pref-t.pref =
    (Kernel.cost s.z-Kernel.cost t.z)*damp s.p s.l +
      Kernel.cost t.z*(damp s.p s.l-damp t.p t.l) by unfold pref; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (damp_pos _ _),abs_of_pos (cost_pos _)]
  linarith only [h₁,h₃]

theorem coeff_bound (s : Site A B) (ha : 0 ≤ A) (hc : ShapeBound C) :
    s.pref * |s.val| ≤ allowance A * (32*C*B) :=
  (s.basic ha hc).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (allowance_pos ha).le s.q_le)
    (mul_nonneg (mul_nonneg (by norm_num) hc.pos.le) s.packet.nonneg))

theorem Near.result_of_le (h : Near s t δ) (ha : 1 ≤ A) (hc : ShapeBound C)
    (hl : t.l ≤ s.l) : |s.result-t.result| ≤ transportCost A * C * B * δ := by
  have hA : 0 ≤ A := by linarith
  have hδ := h.small.1
  have hE := allowance_pos hA
  have hB := s.packet.nonneg
  have hC := hc.pos
  have hcoeff : |s.a-t.a| ≤ A*δ := h.coeff.trans
    (mul_le_mul_of_nonneg_left (by nlinarith [h.small.2]) hA)
  have h₁ := mul_le_mul hcoeff (s.coeff_bound hA hc)
    (mul_nonneg s.pref_pos.le (abs_nonneg _)) (mul_nonneg hA hδ)
  have h₂ := mul_le_mul t.size (h.vary ha hc hl)
    (mul_nonneg s.pref_pos.le (abs_nonneg _)) hA
  have h₃ : |s.pref-t.pref| * |t.val| ≤
      allowance A * (3+3*A) * δ * (32*C*B) := by
    refine (mul_le_mul_of_nonneg_right (h.pref_change ha hl) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (t.val_le hc) (by positivity)
  have h₄ := mul_le_mul t.size h₃ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA
  rw [show s.result-t.result = (s.a-t.a)*(s.pref*s.val) +
      (t.a*(s.pref*(s.val-t.val)) + t.a*((s.pref-t.pref)*t.val)) by unfold result; ring]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  simp only [abs_mul,abs_of_pos s.pref_pos]
  unfold transportCost
  linarith only [h₁,h₂,h₄]

theorem Near.bound (h : Near s t δ) (ha : 1 ≤ A) (hc : ShapeBound C) :
    |s.result-t.result| ≤ transportCost A * C * B * δ := by
  rcases le_total t.l s.l with hl|hl
  · exact h.result_of_le ha hc hl
  rw [abs_sub_comm]
  exact h.symm.result_of_le ha hc hl

/-- The small factor q is retained, for comparison with the missing endpoint. -/
theorem result_decay (s : Site A B) (ha : 1 ≤ A) (hc : ShapeBound C) :
    |s.result| ≤ A * allowance A * (32*C*B) * s.q := by
  exact (s.result_le (by linarith) hc).trans_eq (by ring)

end Site

end Froissart.Kernel
