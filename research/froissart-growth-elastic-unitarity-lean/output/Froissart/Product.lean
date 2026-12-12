module

public import Froissart.HeineReal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Product of two Legendre functions of the second kind

We write the Heine integrals on the full real line. A single positive double
integrand has two descriptions, related by translations of its sections.
One order of integration gives the product and the opposite one gives the
hyperbolic convolution. No contour continuation or unproved product formula
enters the argument.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace Froissart

/-- The upper component of the two-particle Landau surface, parametrized by rapidity. -/
def rapidity (x y u : ℝ) : ℝ := x*y + radial x * radial y * cosh u

variable {x y : ℝ}

theorem one_lt_rapidity (hx : 1 < x) (hy : 1 < y) (u : ℝ) :
    1 < rapidity x y u := by
  have hp := mul_pos (mul_pos (radial_pos hx) (radial_pos hy)) (cosh_pos u)
  unfold rapidity
  nlinarith

private theorem translate {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (he : a^2 - b^2 = c^2) :
    ∃ t : ℝ, ∀ v : ℝ, a * cosh v + b * sinh v = c * cosh (v + t) := by
  refine ⟨arsinh (b / c), fun v => ?_⟩
  have h₁ : c * cosh (arsinh (b/c)) = a := by
    apply (sq_eq_sq₀ (mul_pos hc (cosh_pos _)).le ha.le).mp
    rw [mul_pow, cosh_arsinh, Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  have h₂ : c * sinh (arsinh (b/c)) = b := by
    rw [sinh_arsinh, mul_div_cancel₀ _ hc.ne']
  rw [cosh_add]
  linear_combination -cosh v * h₁ - sinh v * h₂

/-- A symmetric computation, before the two different section translations. -/
private def mixed (x y u v : ℝ) : ℝ :=
  rapidity x y u + ((radial x*y + x*radial y*cosh u)*cosh v + radial y*sinh u*sinh v)

private theorem mixed_left (hx : 1 < x) (hy : 1 < y) (u : ℝ) :
    ∃ t : ℝ, ∀ v, mixed x y u v = heineBase (rapidity x y u) (v + t) := by
  obtain ⟨t, ht⟩ := translate
    (a := radial x*y + x*radial y*cosh u) (b := radial y*sinh u)
    (add_pos (mul_pos (radial_pos hx) (by linarith))
      (mul_pos (mul_pos (by linarith) (radial_pos hy)) (cosh_pos u)))
    (radial_pos (one_lt_rapidity hx hy u)) (by
      rw [radial_sq (one_lt_rapidity hx hy u)]
      unfold rapidity
      linear_combination (y^2 - (radial y)^2 * cosh u^2) * radial_sq hx +
        (radial y)^2 * cosh_sq_sub_sinh_sq u + radial_sq hy)
  exact ⟨t, fun v => by rw [mixed, heineBase, ht]⟩

private theorem mixed_right (hx : 1 < x) (y v : ℝ) :
    ∃ t : ℝ, ∀ u, mixed x y u v = heineBase x v * heineBase y (u + t) := by
  obtain ⟨t, ht⟩ := translate
    (a := radial x + x*cosh v) (b := sinh v)
    (add_pos (radial_pos hx) (mul_pos (by linarith) (cosh_pos v)))
    (heineBase_pos hx v) (by
      unfold heineBase
      linear_combination (1 - cosh v^2) * radial_sq hx + cosh_sq_sub_sinh_sq v)
  refine ⟨t, fun u => ?_⟩
  have h := ht u
  unfold mixed rapidity heineBase
  unfold heineBase at h
  linear_combination radial y * h

private def density (n : ℕ) (x y u v : ℝ) := (mixed x y u v ^ (n + 1))⁻¹

private theorem integral_density_left (n : ℕ) (hx : 1 < x) (hy : 1 < y) (u : ℝ) :
    (∫ v, density n x y u v) = 2 * qLeg n (rapidity x y u) := by
  obtain ⟨t, ht⟩ := mixed_left hx hy u
  have h : density n x y u = fun v => heinePower n (rapidity x y u) (v + t) := by
    funext v
    rw [density, ht, heinePower]
  rw [h, integral_add_right_eq_self, integral_heinePower]

private theorem integral_density_right (n : ℕ) (hx : 1 < x) (y v : ℝ) :
    (∫ u, density n x y u v) = heinePower n x v * (2 * qLeg n y) := by
  obtain ⟨t, ht⟩ := mixed_right hx y v
  have h : (fun u => density n x y u v) =
      fun u => heinePower n x v * heinePower n y (u + t) := by
    funext u
    rw [density, ht, mul_pow, mul_inv, heinePower, heinePower]
  rw [h, integral_const_mul, integral_add_right_eq_self, integral_heinePower]

private theorem density_pos (n : ℕ) (hx : 1 < x) (hy : 1 < y) (u v : ℝ) :
    0 < density n x y u v := by
  obtain ⟨t, ht⟩ := mixed_left hx hy u
  rw [density, ht]
  exact heinePower_pos n (one_lt_rapidity hx hy u) _

private theorem integrable_density (n : ℕ) (hx : 1 < x) (hy : 1 < y) :
    Integrable (Function.uncurry (density n x y)) (volume.prod volume) := by
  have hcont : Continuous (Function.uncurry (density n x y)) := by
    apply Continuous.inv₀
    · simp only [mixed, rapidity]
      fun_prop
    · intro p
      obtain ⟨t, ht⟩ := mixed_left hx hy p.1
      exact pow_ne_zero _ (by rw [ht]; exact (heineBase_pos (one_lt_rapidity hx hy _) _).ne')
  apply (integrable_prod_iff' hcont.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with v
    apply Integrable.of_integral_ne_zero
    change (∫ u, density n x y u v) ≠ 0
    rw [integral_density_right n hx]
    exact (mul_pos (heinePower_pos n hx v) (mul_pos two_pos (qLeg_pos n hy))).ne'
  · have h : (fun v => ∫ u, ‖density n x y u v‖) =
        fun v => heinePower n x v * (2 * qLeg n y) := by
      funext v
      simp_rw [Real.norm_of_nonneg (density_pos n hx hy _ _).le]
      exact integral_density_right n hx y v
    change Integrable (fun v => ∫ u, ‖density n x y u v‖)
    rw [h]
    exact (integrable_heinePower n hx).mul_const _

/-- Hyperbolic product formula, with actual convergence and every degree allowed. -/
theorem qLeg_mul_rapidity (n : ℕ) (hx : 1 < x) (hy : 1 < y) :
    qLeg n x * qLeg n y = ∫ u in Ioi 0, qLeg n (rapidity x y u) := by
  have h := integral_integral_swap (integrable_density n hx hy)
  simp_rw [integral_density_left n hx hy, integral_density_right n hx y] at h
  rw [integral_const_mul, integral_mul_const, integral_heinePower] at h
  have h' := integral_comp_abs (f := fun u => qLeg n (rapidity x y u))
  simp only [rapidity, Real.cosh_abs] at h'
  unfold rapidity at h ⊢
  rw [h'] at h
  linarith

theorem integrableOn_qLeg_rapidity (n : ℕ) (hx : 1 < x) (hy : 1 < y) :
    IntegrableOn (fun u => qLeg n (rapidity x y u)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [← qLeg_mul_rapidity n hx hy]
  exact (mul_pos (qLeg_pos n hx) (qLeg_pos n hy)).ne'

end Froissart
