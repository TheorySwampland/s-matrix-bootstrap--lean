module

public import Froissart.SeedTransferLogPoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform half-Hölder continuity in transfer and log energy

The bounded-energy region uses the original estimate on each bank.
At high energies both moving coordinates stay in a fixed phase region.
The two square-root sums then have size at least a fixed multiple of
the square root of the first energy. Dividing the logarithmic difference
by this scale removes the energy factor in the coordinate modulus.
-/

@[expose] public section

noncomputable section

open Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedTransfer

open Profile (X Time energy energy_ge)
open SeedLog (L logArg logArg_pos logArg_norm_sq logArg_holder L_re L_holder
  L_im_above L_im_above_lower L_im_below)
open SeedOptical (H)

private theorem log_diff_le {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a - b ≤ m * b) :
    log a - log b ≤ m := by
  rw [← Real.log_div ha.ne' hb.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
  rwa [div_sub_one hb.ne', div_le_iff₀ hb]

private theorem logArg_relative {b : Bool} {v w : ℂ} {y d : ℝ}
    (hv : OnSide b v) (hw : OnSide b w) (hy : y ≤ 16 * ‖logArg b w‖^2)
    (hd : 0 ≤ d) (h : dist v w ≤ 4 * y * d) :
    log ‖logArg b v‖ - log ‖logArg b w‖ ≤ 8 * √d := by
  refine log_diff_le (logArg_pos b v) (logArg_pos b w)
    ((norm_sub_norm_le (logArg b v) (logArg b w)).trans ?_)
  rw [← dist_eq_norm]
  have hh := logArg_holder hv hw
  rw [← Real.sqrt_eq_rpow] at hh
  refine hh.trans (Real.sqrt_le_iff.mpr ⟨by positivity, h.trans ?_⟩)
  rw [mul_pow, mul_pow, Real.sq_sqrt hd]
  linarith only [mul_le_mul_of_nonneg_right hy hd]

/-- Equal imaginary parts are required. Crossing a branch endpoint
instead uses the separate bounded-energy estimate below. -/
theorem L_dist_of_scale {b : Bool} {v w : ℂ} {y d : ℝ}
    (hv : OnSide b v) (hw : OnSide b w) (him : (L b v).im = (L b w).im)
    (ha : y ≤ 16 * ‖logArg b v‖^2) (hb : y ≤ 16 * ‖logArg b w‖^2)
    (hd : 0 ≤ d) (h : dist v w ≤ 4 * y * d) :
    dist (L b v) (L b w) ≤ 16 * √d := by
  have h₁ := logArg_relative hv hw hb hd h
  have h₂ := logArg_relative hw hv ha hd (by rwa [dist_comm])
  rw [Complex.dist_of_im_eq him, Real.dist_eq, L_re, L_re, Real.log_pow, Real.log_pow,
    Nat.cast_two, abs_le]
  constructor <;> linarith only [h₁, h₂]

variable {x x' : X} {z z' : Time}

theorem L_im_eq (i : Channel) (b : Bool) (x x' : X) (hz : 21 ≤ energy z)
    (hz' : 21 ≤ energy z') :
    (L b (coordinate i (point x z))).im = (L b (coordinate i (point x' z'))).im := by
  cases i with
  | s =>
    rw [coordinate_s, coordinate_s, L_im_below b (by linarith only [x.property.2] : x.val ≤ 20),
      L_im_below b (by linarith only [x'.property.2] : x'.val ≤ 20)]
  | t =>
    rw [coordinate_t, coordinate_t]
    cases b
    · rw [L_im_above_lower hz, L_im_above_lower hz']
    · rw [L_im_above hz, L_im_above hz']
  | u =>
    rw [coordinate_u, coordinate_u,
      L_im_below b (by linarith only [x.property.1, hz] : 4 - x.val - energy z ≤ 20),
      L_im_below b (by linarith only [x'.property.1, hz'] : 4 - x'.val - energy z' ≤ 20)]

theorem logArg_sq_floor {i : Channel} (hi : i ≠ .s) (b : Bool) (x : X) (z : Time) :
    energy z - 21 ≤ ‖logArg b (coordinate i (point x z))‖ ^ 2 := by
  linarith only [energy_le_coordinate hi x z,
    (abs_le.mp (logArg_norm_sq b (coordinate i (point x z)))).1]

theorem L_dist_large {i : Channel} (hi : i ≠ .s) (b : Bool) (hy : 100 ≤ energy z)
    (h : delta x x' z z' ≤ 1) :
    dist (L b (coordinate i (point x z))) (L b (coordinate i (point x' z'))) ≤
      16 * √(delta x x' z z') := by
  have ht := (time_le_delta x x' z z').trans h
  have hy' : energy z ≤ 3 * energy z' := energy_le (by rwa [dist_comm])
  have him := L_im_eq i b x x' (show 21 ≤ energy z by linarith only [hy])
    (show 21 ≤ energy z' by linarith only [hy, hy'])
  exact L_dist_of_scale (coordinate_onSide i b x z) (coordinate_onSide i b x' z') him
    (show energy z ≤ 16 * ‖logArg b (coordinate i (point x z))‖^2 by
      linarith only [hy, logArg_sq_floor hi b x z])
    (by linarith only [hy, hy', logArg_sq_floor hi b x' z'])
    (delta_nonneg _ _ _ _) (coordinate_dist i h)

private theorem L_dist_small (i : Channel) (b : Bool)
    (h : dist (coordinate i (point x z)) (coordinate i (point x' z')) ≤
      400 * delta x x' z z') :
    dist (L b (coordinate i (point x z))) (L b (coordinate i (point x' z'))) ≤
      160 * √(delta x x' z z') := by
  have hh := L_holder (coordinate_onSide i b x z) (coordinate_onSide i b x' z')
  rw [← Real.sqrt_eq_rpow] at hh
  have hd : √(dist (coordinate i (point x z)) (coordinate i (point x' z'))) ≤
      20 * √(delta x x' z z') := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (delta_nonneg _ _ _ _)]
    linarith only [h]
  linarith only [hh, hd]

/-- The same constant works on both banks, independent of the energy. -/
theorem L_dist (i : Channel) (b : Bool) (h : delta x x' z z' ≤ 1) :
    dist (L b (coordinate i (point x z))) (L b (coordinate i (point x' z'))) ≤
      160 * √(delta x x' z z') := by
  have hd := delta_nonneg x x' z z'
  by_cases hi : i = .s
  · subst i
    apply L_dist_small
    rw [coordinate_s_dist]
    exact (space_le_delta _ _ _ _).trans (le_mul_of_one_le_left hd (by norm_num))
  rcases le_total (energy z) 100 with hy | hy
  · exact L_dist_small i b ((coordinate_dist i h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hy] : 4 * energy z ≤ 400) hd))
  exact (L_dist_large hi b hy h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

/-- Joint local modulus on the full half-strip. No permutation restriction is used. -/
theorem H_dist (i j k : Channel) (b : Bank) (h : delta x x' z z' ≤ 1) :
    dist (H i j k b (point x z)) (H i j k b (point x' z')) ≤
      480 * √(delta x x' z z') := by
  rw [H, H]
  exact (dist_sub_sub_le _ _ _ _).trans ((add_le_add
    ((dist_add_add_le _ _ _ _).trans (add_le_add (L_dist j (b j) h) (L_dist k (b k) h)))
    (L_dist i (b i) h)).trans_eq (by ring))

theorem H_holder (i j k : Channel) (b : Bank) (h : delta x x' z z' ≤ 1) :
    dist (H i j k b (point x z)) (H i j k b (point x' z')) ≤
      480 * delta x x' z z' ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  exact H_dist i j k b h

end Froissart.SeedTransfer
