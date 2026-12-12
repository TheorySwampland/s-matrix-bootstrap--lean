module

public import Froissart.SeedOptical
public import Froissart.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinates and the size of the logarithm on the transfer strip

The profile has bounded first coordinate and logarithmic second parameter.
The signed logarithm has two positive terms and a subtracted term bounded
below even at the cuts. All estimates keep the prescribed bank.
-/

@[expose] public section

noncomputable section

open Real Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedTransfer

open Profile (X Time energy energy_ge)
open SeedLog (L logArg logArg_ge logArg_pos logArg_norm_sq L_re L_im_le)
open SeedOptical (H)

def point (x : X) (z : Time) : Point := (x.val, energy z)

def delta (x x' : X) (z z' : Time) : ℝ := dist x x' + dist z z'

variable {x x' : X} {z z' : Time}

theorem delta_nonneg (x x' : X) (z z' : Time) : 0 ≤ delta x x' z z' :=
  add_nonneg dist_nonneg dist_nonneg

theorem delta_comm (x x' : X) (z z' : Time) : delta x' x z' z = delta x x' z z' := by
  rw [delta, delta, dist_comm x' x, dist_comm z' z]

theorem space_le_delta (x x' : X) (z z' : Time) : dist x x' ≤ delta x x' z z' :=
  le_add_of_nonneg_right dist_nonneg

theorem time_le_delta (x x' : X) (z z' : Time) : dist z z' ≤ delta x x' z z' :=
  le_add_of_nonneg_left dist_nonneg

theorem energy_pos (z : Time) : 0 < energy z :=
  (by norm_num : (0 : ℝ) < 4).trans_le (energy_ge z)

theorem log_energy_nonneg (z : Time) : 0 ≤ log (energy z) :=
  log_nonneg ((by norm_num : (1 : ℝ) ≤ 4).trans (energy_ge z))

theorem energy_dist (h : dist z z' ≤ 1) :
    dist (energy z) (energy z') ≤ 2 * energy z * dist z z' := by
  have hd : |z'.val - z.val| = dist z z' := by
    rw [dist_comm z z', Subtype.dist_eq, Real.dist_eq]
  have hb := Real.abs_exp_sub_one_le (hd.le.trans h)
  rw [hd] at hb
  have he : energy z' - energy z = energy z * (exp (z'.val - z.val) - 1) := by
    rw [mul_sub, mul_one, energy, energy, mul_assoc, ← Real.exp_add,
      show z.val + (z'.val - z.val) = z'.val by ring]
  rw [dist_comm (energy z), Real.dist_eq, he, abs_mul, abs_of_pos (energy_pos z)]
  exact (mul_le_mul_of_nonneg_left hb (energy_pos z).le).trans_eq (by ring)

theorem energy_le (h : dist z z' ≤ 1) : energy z' ≤ 3 * energy z := by
  have hd := energy_dist h
  rw [dist_comm (energy z), Real.dist_eq] at hd
  linarith only [(le_abs_self _).trans hd, mul_le_mul_of_nonneg_left h (energy_pos z).le]

theorem coordinate_s (x : X) (z : Time) : coordinate .s (point x z) = (x.val : ℂ) := rfl

theorem coordinate_t (x : X) (z : Time) : coordinate .t (point x z) = (energy z : ℂ) := rfl

theorem coordinate_u (x : X) (z : Time) :
    coordinate .u (point x z) = ((4 - x.val - energy z : ℝ) : ℂ) := by
  simp only [coordinate, point, Complex.ofReal_sub, Complex.ofReal_ofNat]

theorem coordinate_onSide (i : Channel) (b : Bool) (x : X) (z : Time) :
    OnSide b (coordinate i (point x z)) := by
  cases i <;> cases b <;> simp [coordinate, point, OnSide]

theorem coordinate_s_dist (x x' : X) (z z' : Time) :
    dist (coordinate .s (point x z)) (coordinate .s (point x' z')) = dist x x' :=
  Complex.isometry_ofReal.dist_eq x.val x'.val

theorem coordinate_t_dist (x x' : X) (z z' : Time) :
    dist (coordinate .t (point x z)) (coordinate .t (point x' z')) =
      dist (energy z) (energy z') :=
  Complex.isometry_ofReal.dist_eq (energy z) (energy z')

theorem point_dist (h : delta x x' z z' ≤ 1) :
    dist (point x z) (point x' z') ≤ 2 * energy z * delta x x' z z' := by
  have hs := space_le_delta x x' z z'
  have ht := time_le_delta x x' z z'
  have hy : 1 ≤ 2 * energy z := by linarith only [energy_ge z]
  change max (dist (coordinate .s (point x z)) (coordinate .s (point x' z')))
    (dist (coordinate .t (point x z)) (coordinate .t (point x' z'))) ≤ _
  rw [coordinate_s_dist, coordinate_t_dist]
  exact max_le (hs.trans (le_mul_of_one_le_left (delta_nonneg _ _ _ _) hy))
    ((energy_dist (ht.trans h)).trans (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hy)))

theorem coordinate_dist (i : Channel) (h : delta x x' z z' ≤ 1) :
    dist (coordinate i (point x z)) (coordinate i (point x' z')) ≤
      4 * energy z * delta x x' z z' :=
  (dist_coordinate_le i (point x z) (point x' z')).trans
    ((mul_le_mul_of_nonneg_left (point_dist h) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

theorem coordinate_s_norm (x : X) (z : Time) : ‖coordinate .s (point x z)‖ = x.val := by
  rw [coordinate_s, Complex.norm_real, Real.norm_of_nonneg (by linarith only [x.property.1] : 0 ≤ x.val)]

theorem coordinate_t_norm (x : X) (z : Time) : ‖coordinate .t (point x z)‖ = energy z := by
  rw [coordinate_t, Complex.norm_real, Real.norm_of_nonneg (energy_pos z).le]

theorem coordinate_u_norm (x : X) (z : Time) :
    ‖coordinate .u (point x z)‖ = x.val + energy z - 4 := by
  rw [coordinate_u, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos
    (by linarith only [x.property.1, energy_ge z] : 4 - x.val - energy z ≤ 0)]
  ring

theorem coordinate_norm_le (i : Channel) (x : X) (z : Time) :
    ‖coordinate i (point x z)‖ ≤ 5 * energy z := by
  cases i <;>
    simp only [coordinate_s_norm, coordinate_t_norm, coordinate_u_norm] <;>
    linarith only [x.property.2, energy_ge z]

theorem energy_le_coordinate {i : Channel} (hi : i ≠ .s) (x : X) (z : Time) :
    energy z ≤ ‖coordinate i (point x z)‖ := by
  cases i with
  | s => exact (hi rfl).elim
  | t => exact (coordinate_t_norm x z).symm.le
  | u => rw [coordinate_u_norm]; linarith only [x.property.1]

/-- No lower bound on the distance to a cut is needed. -/
theorem L_re_ge (b : Bool) (v : ℂ) : -2 ≤ (L b v).re := by
  have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (logArg_ge b v)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one] at hh
  rw [L_re, Real.log_pow, Nat.cast_two]
  linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem L_re_le (i : Channel) (b : Bool) (x : X) (z : Time) :
    (L b (coordinate i (point x z))).re ≤ log (energy z) + 4 := by
  have hh : ‖logArg b (coordinate i (point x z))‖ ^ 2 ≤ energy z * 2^4 := by
    linarith only [(abs_le.mp (logArg_norm_sq b (coordinate i (point x z)))).2,
      coordinate_norm_le i x z, energy_ge z]
  rw [L_re]
  refine (Real.log_le_log (sq_pos_of_pos (logArg_pos _ _)) hh).trans ?_
  rw [Real.log_mul (energy_pos z).ne' (by norm_num), Real.log_pow,
    show ((4 : ℕ) : ℝ) = 4 by norm_num]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem H_re_le (i j k : Channel) (b : Bank) (x : X) (z : Time) :
    (H i j k b (point x z)).re ≤ 2 * log (energy z) + 10 := by
  rw [H, Complex.sub_re, Complex.add_re]
  linarith only [L_re_le j (b j) x z, L_re_le k (b k) x z,
    L_re_ge (b i) (coordinate i (point x z))]

theorem H_re_ge (i j k : Channel) (b : Bank) (x : X) (z : Time) :
    -log (energy z) - 8 ≤ (H i j k b (point x z)).re := by
  rw [H, Complex.sub_re, Complex.add_re]
  linarith only [L_re_le i (b i) x z, L_re_ge (b j) (coordinate j (point x z)),
    L_re_ge (b k) (coordinate k (point x z))]

theorem H_im_le (i j k : Channel) (b : Bank) (p : Point) :
    |(H i j k b p).im| ≤ 3 * π := by
  have hi := abs_le.mp (L_im_le (b i) (coordinate i p))
  have hj := abs_le.mp (L_im_le (b j) (coordinate j p))
  have hk := abs_le.mp (L_im_le (b k) (coordinate k p))
  rw [H, Complex.sub_im, Complex.add_im, abs_le]
  constructor <;> linarith only [hi.1, hi.2, hj.1, hj.2, hk.1, hk.2]

theorem H_norm_le_sharp (i j k : Channel) (b : Bank) (x : X) (z : Time) :
    ‖H i j k b (point x z)‖ ≤ 2 * log (energy z) + 22 := by
  have hr : |(H i j k b (point x z)).re| ≤ 2 * log (energy z) + 10 :=
    abs_le.mpr ⟨by linarith only [H_re_ge i j k b x z, log_energy_nonneg z], H_re_le i j k b x z⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith only [hr, H_im_le i j k b (point x z), Real.pi_le_four]

theorem H_norm_le (i j k : Channel) (b : Bank) (x : X) (z : Time) :
    ‖H i j k b (point x z)‖ ≤ 3 * log (energy z) + 24 := by
  linarith only [H_norm_le_sharp i j k b x z, log_energy_nonneg z]

end Froissart.SeedTransfer
