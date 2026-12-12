module

public import Froissart.SeedWeight
public import Froissart.SeedJump
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing a fixed polynomial power in the transfer chart

We first bound a change of scale in logarithmic time. The division
estimate then separates the change of the numerator and that of the scale.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedTransfer

open Real
open Profile (Time energy energy_ge)
open SeedWeight (budget)

def weight (z : Time) := energy z ^ budget

theorem weight_pos (z : Time) : 0 < weight z :=
  Real.rpow_pos_of_pos (by linarith [energy_ge z]) _

theorem log_energy (z : Time) : Real.log (energy z) = Real.log 4 + z.val := by
  rw [energy,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]

theorem weight_ratio (z t : Time) :
    weight t / weight z = Real.exp ((t.val-z.val)*budget) := by
  have hp (w : Time) : 0 < energy w := by linarith [energy_ge w]
  rw [weight,weight,Real.rpow_def_of_pos (hp t),Real.rpow_def_of_pos (hp z),
    ← Real.exp_sub,log_energy,log_energy,← sub_mul,add_sub_add_left_eq_sub]

theorem ratio_dist {z t : Time} (ht : dist z t ≤ 1/2) :
    |weight t / weight z - 1| ≤ 4*dist z t := by
  have he : |(t.val-z.val)*budget| ≤ 2 * dist z t := by
    rw [abs_mul, abs_of_pos (by norm_num [budget] : 0 < budget), dist_comm z t,
      Subtype.dist_eq t,Real.dist_eq,mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num [budget]) (abs_nonneg _)
  rw [weight_ratio]
  refine (Real.abs_exp_sub_one_le (he.trans (by linarith))).trans ?_
  linarith

def normalized (a : ℂ) (z : Time) := a / (weight z : ℂ)

theorem norm_normalized (a : ℂ) (z : Time) :
    ‖normalized a z‖ = ‖a‖ / weight z := by
  rw [normalized,norm_div,Complex.norm_real,Real.norm_of_nonneg (weight_pos z).le]

theorem normalized_dist (a b : ℂ) {z t : Time} (ht : dist z t ≤ 1/2) :
    dist (normalized a z) (normalized b t) ≤
      dist a b / weight z + ‖normalized b t‖ * (4*dist z t) := by
  have h₁ := Complex.ofReal_ne_zero.mpr (weight_pos z).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (weight_pos t).ne'
  have he : normalized a z - normalized b t =
      normalized (a-b) z + normalized b t * (((weight t / weight z - 1 : ℝ) : ℂ)) := by
    unfold normalized
    push_cast
    field_simp
    ring
  rw [dist_eq_norm, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_normalized (a-b), norm_mul, Complex.norm_real,Real.norm_eq_abs,dist_eq_norm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ratio_dist ht) (norm_nonneg _))

theorem restore (a : ℂ) (z : Time) :
    (↑(energy z ^ budget) : ℂ) * normalized a z = a :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (weight_pos z).ne')

end Froissart.SeedTransfer
