module

public import Froissart.RateApprox
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact lower factor in the filtered Cauchy kernel

Here `tail n x t` includes the manuscript's factor `2 / d`, but not
the density or `1 / π`. Its two geometric terms have opposite signs.
Using the inverse conformal relation separates out a resolvent times a
power and leaves a positive geometric remainder. The statement below is
pointwise. Coefficientwise positivity is proved separately.
-/

@[expose] public section

noncomputable section

open Real Set Finset

namespace Froissart.Rate

/-- Kernel after subtracting powers through degree `n`, for physical transfer. -/
def tail (n : ℕ) (x t : ℝ) : ℝ :=
  2 / d / ((r x)⁻¹ - r x) *
    ((r t / r x) ^ (n + 1) / (1 - r t / r x) -
      (r t * r x) ^ (n + 1) / (1 - r t * r x))

/-- Nonnegative coefficient of the geometric remainder. -/
def tailCoeff (n : ℕ) (x : ℝ) : ℝ :=
  2 / d * r x ^ 2 * ∑ j ∈ Finset.range n, (r x ^ 2) ^ j

theorem tailCoeff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ tailCoeff n x := by
  unfold tailCoeff d
  positivity

theorem r_strictMono : StrictMonoOn r (Iio (c - d)) := by
  intro t ht x hx htx
  have hd : 0 < d := by norm_num [d]
  have hx' : 0 < c - x := by have h : x < c - d := hx; linarith
  rw [r, r, exp_lt_exp, neg_lt_neg_iff, Real.arcosh_lt_arcosh
    (div_pos hx' hd) (div_pos (by linarith) hd)]
  exact div_lt_div_of_pos_right (by linarith) hd

theorem r_continuousOn : ContinuousOn r (Iio (c - d)) := by
  have he : r = fun t => exp (φ t - arcosh (c / d)) := by
    funext t
    rw [φ_eq, show arcosh (c/d) - arcosh ((c-t)/d) - arcosh (c/d) =
      -arcosh ((c-t)/d) by ring]
    rfl
  rw [he]
  intro t ht
  exact (Real.continuous_exp.continuousAt.comp
    ((hasDerivAt_φ ht).continuousAt.sub_const _)).continuousWithinAt

variable {x t : ℝ}

theorem r_diff (hx : x ≤ c - d) (ht : t ≤ c - d) :
    2 * (x - t) * r t * r x = d * (r x - r t) * (1 - r t * r x) := by
  linear_combination (r t) * r_equation hx - (r x) * r_equation ht

theorem r_resolvent (htx : t < x) (hx : x < c - d) :
    (x - t)⁻¹ = (2 / d) * r t / ((1 - r t / r x) * (1 - r t * r x)) := by
  have htx' := r_strictMono (show t ∈ Iio (c-d) from htx.trans hx) hx htx
  have hp := r_pos x
  have hd : 0 < d := by norm_num [d]
  have hδ := sub_pos.mpr htx
  have h₁ := sub_pos.mpr ((div_lt_one hp).mpr htx')
  have h₂ := sub_pos.mpr ((mul_le_of_le_one_right (r_pos t).le
    (r_lt_one hx).le).trans_lt (htx'.trans (r_lt_one hx)))
  rw [eq_div_iff (mul_pos h₁ h₂).ne']
  field_simp
  linarith [r_diff hx.le (htx.trans hx).le]

private theorem tail_scalar {u v : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hvu : v < u) (n : ℕ) :
    2 / d / (u⁻¹ - u) *
        ((v / u) ^ (n + 1) / (1 - v / u) - (v * u) ^ (n + 1) / (1 - v * u)) =
      (v / u) ^ n * ((2 / d) * v / ((1 - v / u) * (1 - v * u)) +
        (2 / d * u ^ 2 * ∑ j ∈ Finset.range n, (u ^ 2) ^ j) * v * (1 - v * u)⁻¹) := by
  have h₁ := sub_pos.mpr ((div_lt_one hu).mpr hvu)
  have h₂ := sub_pos.mpr ((mul_le_of_le_one_right hv.le hu'.le).trans_lt (hvu.trans hu'))
  have h₃ : 0 < 1 - u ^ 2 := by nlinarith
  have hd : 0 < d := by norm_num [d]
  have hh : (∑ j ∈ Finset.range n, (u ^ 2) ^ j) = (1 - (u ^ 2) ^ n) / (1 - u ^ 2) :=
    (eq_div_iff h₃.ne').mpr (geom_sum_mul_neg (u ^ 2) n)
  have hpow : (v * u) ^ (n + 1) = (v / u) ^ n * (u ^ 2) ^ n * (v * u) := by
    rw [← mul_pow, show v / u * u ^ 2 = v * u by field_simp, pow_succ]
  rw [hh, hpow, pow_succ (v / u), show u⁻¹ - u = (1 - u ^ 2) / u by field_simp]
  field_simp
  linear_combination -(mul_inv_cancel₀ h₂.ne')

theorem tail_factor (n : ℕ) (htx : t < x) (hx : x < c - d) :
    tail n x t = (r t / r x) ^ n *
      ((x - t)⁻¹ + tailCoeff n x * r t * (1 - r t * r x)⁻¹) := by
  have htx' := r_strictMono (show t ∈ Iio (c-d) from htx.trans hx) hx htx
  rw [r_resolvent htx hx]
  exact tail_scalar (r_pos x) (r_lt_one hx) (r_pos t) htx' n

/-- The correction to the light resolvent with pole moved right to `b`. -/
theorem tail_sub (n : ℕ) (htx : t < x) (hxb : x ≤ b) :
    tail n x t - (r t / r x) ^ n * (b - t)⁻¹ = (r t / r x) ^ n *
      ((b - x) * (x - t)⁻¹ * (b - t)⁻¹ + tailCoeff n x * r t * (1 - r t * r x)⁻¹) := by
  have hx := hxb.trans_lt (show b < c - d by norm_num [b, c, d])
  have h₁ := sub_pos.mpr htx
  have h₂ := sub_pos.mpr (htx.trans_le hxb)
  have hres : (b - x) * (x - t)⁻¹ * (b - t)⁻¹ = (x - t)⁻¹ - (b - t)⁻¹ := by
    field_simp
    ring
  rw [tail_factor n htx hx, hres]
  ring

end Froissart.Rate
