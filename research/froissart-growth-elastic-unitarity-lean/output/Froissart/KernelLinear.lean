module

public import Froissart.KernelResult
public import Froissart.State
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized elastic kernel as a continuous real bilinear map
-/

@[expose] public section

noncomputable section

open Real MeasureTheory

namespace Froissart.Kernel

open Profile (X Time State Input)

variable {A C P p q R : ℝ} {f g : Packet}

theorem fold_add (hf : Integrable (integrand p q R f) (ray.prod ray))
    (hg : Integrable (integrand p q R g) (ray.prod ray)) :
    fold p q R (f+g) = fold p q R f + fold p q R g := by
  unfold fold
  rw [← integral_add hf hg]
  apply integral_congr_ae
  filter_upwards with u
  simp only [integrand,Pi.add_apply]
  ring

theorem fold_smul (c : ℝ) (f : Packet) : fold p q R (c • f) = c * fold p q R f := by
  unfold fold
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [integrand,Pi.smul_apply,smul_eq_mul]
  ring

namespace Estimate

variable (h : Estimate A C P)

include h in
theorem integrable (F G : Input) (x : X) (R : ℝ) :
    Integrable (integrand (Rate.p x) (ratio x) R (Kernel.packet F G x)) (ray.prod ray) :=
  (h.shape.single (h.par.power x).1 (ratio_mem x.property) (h.packet.size F G x) R).1

def app (F G : Input) : State := (h.bounds F G).pack

theorem app_read (F G : Input) (x : X) (z : Time) :
    Profile.read (h.app F G) x z = response F G x z := rfl

theorem app_norm (F G : Input) :
    ‖h.app F G‖ ≤ (3 * totalCost A * C * P) * ‖F‖ * ‖G‖ :=
  (h.bounds F G).norm.trans_eq (by ring)

theorem app_add_left (F G H : Input) : h.app (F+G) H = h.app F H + h.app G H := by
  apply Profile.read_ext
  intro x z
  change response (F+G) H x z = response F H x z + response G H x z
  by_cases hx : 4 < x.val
  · simp only [response,ite_eq_left hx,packet_add_left,
      fold_add (h.integrable F H x (remaining x z)) (h.integrable G H x (remaining x z)),mul_add]
  simp [response,hx]

theorem app_add_right (F G H : Input) : h.app F (G+H) = h.app F G + h.app F H := by
  apply Profile.read_ext
  intro x z
  change response F (G+H) x z = response F G x z + response F H x z
  by_cases hx : 4 < x.val
  · simp only [response,ite_eq_left hx,packet_add_right,
      fold_add (h.integrable F G x (remaining x z)) (h.integrable F H x (remaining x z)),mul_add]
  simp [response,hx]

theorem app_smul_left (c : ℝ) (F G : Input) : h.app (c • F) G = c • h.app F G := by
  apply Profile.read_ext
  intro x z
  change response (c • F) G x z = c * response F G x z
  by_cases hx : 4 < x.val
  · simp only [response,ite_eq_left hx,packet_smul_left,fold_smul]
    ring
  simp [response,hx]

theorem app_smul_right (c : ℝ) (F G : Input) : h.app F (c • G) = c • h.app F G := by
  apply Profile.read_ext
  intro x z
  change response F (c • G) x z = c * response F G x z
  by_cases hx : 4 < x.val
  · simp only [response,ite_eq_left hx,packet_smul_right,fold_smul]
    ring
  simp [response,hx]

def linear : Input →ₗ[ℝ] Input →ₗ[ℝ] State :=
  LinearMap.mk₂ ℝ h.app h.app_add_left h.app_smul_left h.app_add_right h.app_smul_right

def operator : Profile.Kernel :=
  h.linear.mkContinuous₂ (3 * totalCost A * C * P) h.app_norm

theorem operator_read (F G : Input) (x : X) (z : Time) :
    Profile.read (h.operator F G) x z = response F G x z := rfl

theorem operator_norm : ‖h.operator‖ ≤ 3 * totalCost A * C * P := by
  have ht := h.total_pos
  have hp := h.packet.pos
  have hc := h.shape.pos
  exact h.linear.mkContinuous₂_norm_le (by positivity) h.app_norm

end Estimate

end Froissart.Kernel
