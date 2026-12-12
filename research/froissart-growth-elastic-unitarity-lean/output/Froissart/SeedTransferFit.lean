module

public import Froissart.SeedTransferTag
public import Froissart.SeedNeighborhoodKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A global transfer profile from uniform complex neighborhoods

At distance below one quarter in the three complex parameters, use
the ball Schwarz estimate. Otherwise the damping at each endpoint
separately pays for the displacement in the transfer chart.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedTransfer

open Real SeedOptical MeasureTheory
open SeedNeighborhood (C C_pos kernel_le kernel_dist_le)
open Profile (X Time energy_ge)
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

def row (ν : Measure ℝ) (i j k : Channel) (b : Bank) (x : X) (z : Time) :=
  normalized (term ν i j k b (point x z)) z

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {x x' : X} {z z' : Time}

theorem row_size (hν : SeedTrajectory.Supported ν) (i j k : Channel)
    (b : Bank) (x : X) (z : Time) :
    ‖row ν i j k b x z‖ ≤ C / cost i x z := by
  have hp : dist (tag i j k b x z) (tag i j k b x z) ≤ 1/4 := by rw [dist_self]; norm_num
  have he : ‖term ν i j k b (point x z)‖ ≤ C * weight z / cost i x z :=
    kernel_le (b := b i) (v := coordinate i (point x z)) (p := tag i j k b x z) hν
      (energy_ge z) (H_re_le i j k b x z) (H_norm_le i j k b x z) hp
  rw [row,norm_normalized]
  exact (div_le_div_of_nonneg_right he (weight_pos z).le).trans_eq
    (by rw [div_right_comm,mul_div_cancel_right₀ _ (weight_pos z).ne'])

theorem row_bound (hν : SeedTrajectory.Supported ν) (i j k : Channel)
    (b : Bank) (x : X) (z : Time) : ‖row ν i j k b x z‖ ≤ C :=
  (row_size hν i j k b x z).trans (div_le_self C_pos.le (cost_ge i x z))

theorem row_far (hν : SeedTrajectory.Supported ν) (i j k : Channel)
    (b : Bank) (h : delta x x' z z' ≤ 1)
    (hp : 1/4 ≤ dist (tag i j k b x z) (tag i j k b x' z')) :
    ‖row ν i j k b x z‖ ≤ 1920*C*√(delta x x' z z') := by
  refine (row_size hν i j k b x z).trans ?_
  rw [div_le_iff₀ (cost_pos i x z)]
  have he := hp.trans (tag_dist i j k b h)
  linarith only [mul_le_mul_of_nonneg_left he C_pos.le]

theorem row_near (hν : SeedTrajectory.Supported ν) (i j k : Channel)
    (b : Bank) (h : delta x x' z z' ≤ 1)
    (hp : dist (tag i j k b x z) (tag i j k b x' z') < 1/4) :
    dist (term ν i j k b (point x z)) (term ν i j k b (point x' z')) / weight z ≤
      480*C*√(delta x x' z z') := by
  rw [dist_comm] at hp
  have he : dist (term ν i j k b (point x' z')) (term ν i j k b (point x z)) ≤
      C * weight z / cost i x z * dist (tag i j k b x' z') (tag i j k b x z) :=
    kernel_dist_le (b := b i) (v := coordinate i (point x z)) (p := tag i j k b x' z') hν
      (energy_ge z) (H_re_le i j k b x z) (H_norm_le i j k b x z) hp
  rw [dist_comm (tag _ _ _ _ _ _)] at he
  have hf := C_pos
  have hg := weight_pos z
  have hc := cost_pos i x z
  rw [dist_comm, div_le_iff₀ hg]
  refine he.trans ((mul_le_mul_of_nonneg_left (tag_dist i j k b h) (by positivity)).trans_eq ?_)
  field_simp

theorem row_dist (hν : SeedTrajectory.Supported ν) (i j k : Channel)
    (b : Bank) (h : delta x x' z z' ≤ 1) :
    dist (row ν i j k b x z) (row ν i j k b x' z') ≤ 4000*C*√(delta x x' z z') := by
  have h₀ := C_pos
  have hs := sqrt_delta h
  have he := Real.sqrt_nonneg (delta x x' z z')
  have ht := time_le_delta x x' z z'
  rcases le_or_gt (1/2:ℝ) (dist z z') with hi|hi
  · refine (dist_le_norm_add_norm _ _).trans ((add_le_add (row_bound hν i j k b x z)
      (row_bound hν i j k b x' z')).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (hi.trans (ht.trans hs)) h₀.le,h₀]
  by_cases hp : dist (tag i j k b x z) (tag i j k b x' z') < 1/4
  · refine (normalized_dist _ _ hi.le).trans ((add_le_add (row_near hν i j k b h hp)
      (mul_le_mul (row_bound hν i j k b x' z') (mul_le_mul_of_nonneg_left
        (ht.trans hs) (by norm_num : (0:ℝ) ≤ 4)) (by positivity) h₀.le)).trans ?_)
    linarith only [mul_nonneg h₀.le he]
  have hp' := le_of_not_gt hp
  have hp'' := hp'
  rw [dist_comm] at hp''
  have hb := row_far hν i j k b (show delta x' x z' z ≤ 1 by rw [delta_comm]; exact h) hp''
  rw [delta_comm] at hb
  refine (dist_le_norm_add_norm _ _).trans ((add_le_add (row_far hν i j k b h hp') hb).trans ?_)
  linarith only [mul_nonneg h₀.le he]

theorem row_fits (hν : SeedTrajectory.Supported ν) (i j k : Channel) (b : Bank) :
    SeedJump.Fits (row ν i j k b) := by
  have h := C_pos
  exact SeedJump.fits_of_half (M := 4000*C) (by positivity)
    (fun x z => (row_bound hν i j k b x z).trans (by linarith))
    (fun _ _ _ _ h => row_dist hν i j k b h)

end Froissart.SeedTransfer
