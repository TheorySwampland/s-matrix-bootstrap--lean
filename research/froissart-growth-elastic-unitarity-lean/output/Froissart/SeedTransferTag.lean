module

public import Froissart.SeedTransferLog
public import Froissart.SeedTransferScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transfer coordinates in the fixed-radius estimate

The argument displacement can grow with the transfer. Its cost is
absorbed by two powers of the damping denominator, also in the moving
crossed channel. Both choices of base point give the estimate.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedTransfer

open Real SeedOptical SeedSheet
open Profile (X Time)
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

def cost (i : Channel) (x : X) (z : Time) := (1 + ‖coordinate i (point x z)‖)^2

def tag (i j k : Channel) (b : Bank) (x : X) (z : Time) : SeedTrajectory.Triple :=
  (S (b i) (coordinate i (point x z)), coordinate i (point x z), H i j k b (point x z))

theorem cost_ge (i : Channel) (x : X) (z : Time) : 1 ≤ cost i x z :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

theorem cost_pos (i : Channel) (x : X) (z : Time) : 0 < cost i x z :=
  zero_lt_one.trans_le (cost_ge i x z)

theorem cost_norm (i : Channel) (x : X) (z : Time) :
    ‖coordinate i (point x z)‖ ≤ cost i x z := by
  unfold cost
  nlinarith [norm_nonneg (coordinate i (point x z)),sq_nonneg ‖coordinate i (point x z)‖]

variable {x x' : X} {z z' : Time}

theorem sqrt_delta (h : delta x x' z z' ≤ 1) :
    delta x x' z z' ≤ √(delta x x' z z') :=
  le_sqrt_of_sq_le (by nlinarith [delta_nonneg x x' z z'])

theorem coord_delta (i : Channel) (h : delta x x' z z' ≤ 1) :
    dist (coordinate i (point x z)) (coordinate i (point x' z')) ≤
      4 * cost i x z * delta x x' z z' := by
  have hd := delta_nonneg x x' z z'
  by_cases hi : i = .s
  · subst i
    rw [coordinate_s_dist]
    exact (space_le_delta _ _ _ _).trans
      (le_mul_of_one_le_left hd (by linarith [cost_ge .s x z]))
  exact (coordinate_dist i h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((energy_le_coordinate hi x z).trans (cost_norm _ _ _)) (by norm_num)) hd)

theorem sheet_delta (i : Channel) (b : Bool) (h : delta x x' z z' ≤ 1) :
    dist (S b (coordinate i (point x z))) (S b (coordinate i (point x' z'))) ≤
      2 * cost i x z * √(delta x x' z z') := by
  have hd := delta_nonneg x x' z z'
  have hc := cost_ge i x z
  have h₁ := S_holder (coordinate_onSide i b x z) (coordinate_onSide i b x' z')
  rw [← sqrt_eq_rpow] at h₁
  refine h₁.trans (Real.sqrt_le_iff.mpr ⟨by have := cost_pos i x z; positivity,?_⟩)
  rw [mul_pow,Real.sq_sqrt hd,mul_pow]
  exact (coord_delta i h).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) hd)

theorem tag_dist (i j k : Channel) (b : Bank) (h : delta x x' z z' ≤ 1) :
    dist (tag i j k b x z) (tag i j k b x' z') ≤
      480 * cost i x z * √(delta x x' z z') := by
  have hc := cost_pos i x z
  have hm := cost_ge i x z
  have hd := Real.sqrt_nonneg (delta x x' z z')
  simp only [tag,Prod.dist_eq]
  refine max_le ((sheet_delta i (b i) h).trans (mul_le_mul_of_nonneg_right
    (by linarith) hd)) (max_le ?_ ?_)
  · exact (coord_delta i h).trans (mul_le_mul
      (by linarith) (sqrt_delta h) (delta_nonneg _ _ _ _) (by positivity))
  exact (H_dist i j k b h).trans (mul_le_mul_of_nonneg_right (by linarith) hd)

end Froissart.SeedTransfer
