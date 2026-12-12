/-
Parts adapted from lean-DLMF commit 6f0bc494, DLMFMathlib/Analysis/Complex/Joukowski.lean
and DLMF/Legendre/AnalyticNeumannExpansion.lean.
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in vendor/DLMF.LICENSE.
Changes for Atlas 61: foci ±1, positive starting point, annular contraction and
explicit factorization of the logarithmic derivative in place of general contour theory.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Cauchy's formula on a confocal ellipse

The Joukowski pullback of a regular integrand contracts from a circle of
radius r to the unit circle, where the segment is traced in both directions.
For an interior pole, both quadratic roots are inside the circle. Subtracting
the pole at the origin gives winding number one, also when a root is repeated.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Set Metric MeasureTheory
open scoped Real

/-- The sum of the distances from the foci −1 and 1. -/
def ellipseRadius (z : ℂ) : ℝ := ‖z - 1‖ + ‖z + 1‖

/-- The Joukowski map on the punctured plane. -/
def joukowski (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- Counterclockwise for `r > 1`, starting at the right vertex. -/
def ellipsePath (r t : ℝ) : ℂ := joukowski (circleMap 0 r t)

/-- This choice of origin agrees with the hyperbolic parametrization in the manuscript. -/
theorem ellipsePath_cosh (α t : ℝ) :
    ellipsePath (Real.exp α) t = Complex.cosh (α + t * I) := by
  rw [ellipsePath, joukowski, circleMap_zero, ofReal_exp, ← exp_add, cosh, exp_neg]

theorem ellipsePath_re (r t : ℝ) :
    (ellipsePath r t).re = (r + r⁻¹) / 2 * Real.cos t := by
  rw [ellipsePath, joukowski, circleMap_zero_inv, div_ofNat_re, add_re,
    circleMap_zero_re, circleMap_zero_re, Real.cos_neg]
  ring

theorem ellipsePath_im (r t : ℝ) :
    (ellipsePath r t).im = (r - r⁻¹) / 2 * Real.sin t := by
  rw [ellipsePath, joukowski, circleMap_zero_inv, div_ofNat_im, add_im,
    circleMap_zero_im, circleMap_zero_im, Real.sin_neg]
  ring

theorem ellipseRadius_joukowski {w : ℂ} (hw : w ≠ 0) :
    ellipseRadius (joukowski w) = ‖w‖ + ‖w‖⁻¹ := by
  have h₁ : joukowski w - 1 = (w - 1) ^ 2 / (2 * w) := by
    unfold joukowski
    field_simp
    ring
  have h₂ : joukowski w + 1 = (w + 1) ^ 2 / (2 * w) := by
    unfold joukowski
    field_simp
    ring
  have hs : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * ‖w‖ ^ 2 + 2 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, sub_re, add_im, sub_im, one_re, one_im,
      add_zero, sub_zero]
    ring
  rw [ellipseRadius, h₁, h₂, norm_div, norm_div, norm_pow, norm_pow, norm_mul, norm_ofNat,
    ← add_div, hs]
  field_simp [norm_ne_zero_iff.mpr hw]

theorem ellipseRadius_ellipsePath {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ellipseRadius (ellipsePath r t) = r + r⁻¹ := by
  rw [ellipsePath, ellipseRadius_joukowski (circleMap_ne_center hr.ne'),
    norm_circleMap_zero, abs_of_pos hr]

theorem ellipseRadius_ofReal {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ellipseRadius (x : ℂ) = 2 := by
  rw [ellipseRadius, show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonneg (by linarith [hx.1])]
  ring

theorem ellipse_sum_lt {r s : ℝ} (hr : 1 ≤ r) (hrs : r < s) :
    r + r⁻¹ < s + s⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := hr0.trans hrs
  have hp : 1 < r * s := by nlinarith
  have hi := inv_lt_one_of_one_lt₀ hp
  have h : s + s⁻¹ - (r + r⁻¹) = (s - r) * (1 - (r * s)⁻¹) := by
    field_simp
    ring
  linarith [mul_pos (sub_pos.mpr hrs) (sub_pos.mpr hi)]

theorem ellipse_sum_le {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    r + r⁻¹ ≤ s + s⁻¹ := by
  obtain rfl | hrs := hrs.eq_or_lt
  · exact le_rfl
  exact (ellipse_sum_lt hr hrs).le

theorem ellipse_sum_gt_two {r : ℝ} (hr : 1 < r) : 2 < r + r⁻¹ := by
  simpa only [inv_one, one_add_one_eq_two] using ellipse_sum_lt (r := 1) le_rfl hr

theorem ellipsePath_ne {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ellipseRadius z < r + r⁻¹)
    (t : ℝ) : ellipsePath r t ≠ z := fun eq =>
  hz.ne (eq ▸ ellipseRadius_ellipsePath hr t)

theorem ellipsePath_ne_ofReal {r : ℝ} (hr : 1 < r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (t : ℝ) : ellipsePath r t ≠ (x : ℂ) :=
  ellipsePath_ne (zero_lt_one.trans hr) ((ellipseRadius_ofReal hx).trans_lt (ellipse_sum_gt_two hr)) t

theorem deriv_ellipsePath {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    deriv (ellipsePath r) t = I * ((circleMap 0 r t - (circleMap 0 r t)⁻¹) / 2) := by
  have hn : circleMap 0 r t ≠ 0 := circleMap_ne_center hr
  have hd := hasDerivAt_circleMap 0 r t
  have hi := (hasDerivAt_inv hn).comp t hd
  refine (((hd.add hi).div_const (2 : ℂ)).congr_deriv ?_).deriv
  field_simp
  ring

theorem continuous_ellipsePath (r : ℝ) : Continuous (ellipsePath r) := by
  unfold ellipsePath joukowski
  simp_rw [circleMap_zero_inv]
  fun_prop

theorem continuous_deriv_ellipsePath {r : ℝ} (hr : r ≠ 0) :
    Continuous (deriv (ellipsePath r)) := by
  simp_rw [funext (deriv_ellipsePath hr), circleMap_zero_inv]
  fun_prop

/-- An entire traversal of the degenerate ellipse has zero integral. -/
private theorem integral_unit_ellipse (g : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..(2 * π), deriv (ellipsePath 1) t * g (ellipsePath 1 t)) = 0 := by
  let G (t : ℝ) := deriv (ellipsePath 1) t * g (ellipsePath 1 t)
  have hflip (t : ℝ) : circleMap 0 1 (2 * π - t) = (circleMap 0 1 t)⁻¹ := by
    rw [circleMap_zero_inv, inv_one, sub_eq_add_neg, add_comm, periodic_circleMap]
  have h (t : ℝ) : G (2 * π - t) = -G t := by
    dsimp only [G]
    rw [deriv_ellipsePath one_ne_zero, deriv_ellipsePath one_ne_zero, ellipsePath, ellipsePath,
      joukowski, joukowski, hflip, inv_inv, add_comm ((circleMap 0 1 t)⁻¹)]
    ring
  have he := intervalIntegral.integral_comp_sub_left G (2 * π) (a := 0) (b := 2 * π)
  simp_rw [h, intervalIntegral.integral_neg, sub_self, sub_zero] at he
  exact neg_eq_self.mp he

private def ellipsePull (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  w⁻¹ * ((w - w⁻¹) / 2) * g (joukowski w)

private theorem integral_ellipse_as_circle {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..(2 * π), deriv (ellipsePath r) t * g (ellipsePath r t)) =
    ∮ w in C(0, r), ellipsePull g w := by
  rw [circleIntegral]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [deriv_ellipsePath hr.ne', deriv_circleMap, smul_eq_mul, ellipsePull, ellipsePath]
  have hn : circleMap 0 r t ≠ 0 := circleMap_ne_center hr.ne'
  field_simp

/-- A holomorphic integrand on the filled ellipse has zero contour integral.
All deformations stay in the specified ellipse. -/
theorem integral_ellipse_eq_zero {r : ℝ} (hr : 1 ≤ r) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z | ellipseRadius z ≤ r + r⁻¹}) :
    (∫ t in (0 : ℝ)..(2 * π), deriv (ellipsePath r) t * g (ellipsePath r t)) = 0 := by
  have hd (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r \ ball 0 1) :
      DifferentiableAt ℂ (ellipsePull g) w := by
    have hl : 1 ≤ ‖w‖ := by simpa [Metric.mem_ball] using hw.2
    have hu : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall] using hw.1
    have hn := norm_ne_zero_iff.mp (zero_lt_one.trans_le hl).ne'
    have hJ : ellipseRadius (joukowski w) ≤ r + r⁻¹ := by
      rw [ellipseRadius_joukowski hn]
      exact ellipse_sum_le hl hu
    have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := (hasDerivAt_inv hn).differentiableAt
    have hI : DifferentiableAt ℂ (fun z : ℂ => z) w := differentiableAt_id
    exact (hi.mul ((hI.sub hi).div_const 2)).mul
      ((hg _ hJ).differentiableAt.comp w ((hI.add hi).div_const 2))
  rw [integral_ellipse_as_circle (zero_lt_one.trans_le hr)]
  apply Eq.trans _ (integral_unit_ellipse g)
  rw [integral_ellipse_as_circle zero_lt_one]
  exact circleIntegral_eq_of_differentiable_on_annulus_off_countable zero_lt_one hr countable_empty
    (fun w hw => (hd w hw).continuousAt.continuousWithinAt) (fun w hw => hd w
      ⟨ball_subset_closedBall hw.1.1, fun h => hw.1.2 (ball_subset_closedBall h)⟩)

private theorem sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Complex.sqrt, pow_two, ← cpow_add _ _ hz, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,
    cpow_one]

/-- The two preimages of an interior point, counted with multiplicity, lie
strictly inside the corresponding circle. -/
theorem exists_ellipse_roots {r : ℝ} (hr : 1 ≤ r) {z : ℂ} (hz : ellipseRadius z < r + r⁻¹) :
    ∃ a b : ℂ, a ∈ ball 0 r ∧ b ∈ ball 0 r ∧ a + b = 2 * z ∧ a * b = 1 := by
  let a := z + Complex.sqrt (z ^ 2 - 1)
  let b := z - Complex.sqrt (z ^ 2 - 1)
  have hab : a * b = 1 := by
    dsimp only [a, b]
    rw [← sq_sub_sq, sqrt_sq]
    ring
  have hj : joukowski a = z := by
    rw [joukowski, inv_eq_of_mul_eq_one_right hab]
    dsimp only [a, b]
    ring
  have hj' : joukowski b = z := by
    rw [joukowski, inv_eq_of_mul_eq_one_left hab]
    dsimp only [a, b]
    ring
  have hroot (w : ℂ) (hw : w ≠ 0) (he : joukowski w = z) : w ∈ ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! h
    have h' := ellipse_sum_le hr h
    rw [← ellipseRadius_joukowski hw, he] at h'
    exact hz.not_ge h'
  refine ⟨a, b, hroot a (left_ne_zero_of_mul_eq_one hab) hj,
    hroot b (right_ne_zero_of_mul_eq_one hab) hj', ?_, hab⟩
  dsimp only [a, b]
  ring

private theorem logarithmic_ellipse {w z a b : ℂ} (hw : w ≠ 0) (hz : joukowski w ≠ z)
    (ha : w ≠ a) (hb : w ≠ b) (hs : a + b = 2 * z) (hp : a * b = 1) :
    I * ((w - w⁻¹) / 2) * (joukowski w - z)⁻¹ =
      w * I * ((w - a)⁻¹ + (w - b)⁻¹ - (w - 0)⁻¹) := by
  have hq : (w - a) * (w - b) = 2 * w * (joukowski w - z) := by
    rw [joukowski]
    field_simp
    linear_combination -w * hs + hp
  have hsum : w - b + (w - a) = 2 * (w - z) := by linear_combination -hs
  rw [← one_div (w - a), ← one_div (w - b), div_add_div _ _ (sub_ne_zero.mpr ha)
    (sub_ne_zero.mpr hb), one_mul, mul_one, hsum, hq, sub_zero]
  field_simp [sub_ne_zero.mpr hz]
  unfold joukowski
  field_simp
  ring

/-- Logarithmic derivative around any interior point, including both foci. -/
theorem integral_ellipse_inv {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ellipseRadius z < r + r⁻¹) :
    (∫ t in (0 : ℝ)..(2 * π), deriv (ellipsePath r) t * (ellipsePath r t - z)⁻¹) =
      2 * π * I := by
  have hr₀ := zero_lt_one.trans hr
  obtain ⟨a, b, ha, hb, hs, hp⟩ := exists_ellipse_roots hr.le hz
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr₀
  have hint {v : ℂ} (hv : v ∈ ball 0 r) : CircleIntegrable (fun w => (w - v)⁻¹) 0 r :=
    (continuous_circleMap_inv hv).intervalIntegrable _ _
  calc
    _ = ∮ w in C(0, r), ((w - a)⁻¹ + (w - b)⁻¹ - (w - 0)⁻¹) := by
      rw [circleIntegral]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [deriv_ellipsePath hr₀.ne', deriv_circleMap, smul_eq_mul]
      exact logarithmic_ellipse (circleMap_ne_center hr₀.ne') (ellipsePath_ne hr₀ hz t)
        (circleMap_ne_mem_ball ha t) (circleMap_ne_mem_ball hb t) hs hp
    _ = _ := by
      rw [circleIntegral.integral_sub,
        circleIntegral.integral_add (hint ha) (hint hb),
        circleIntegral.integral_sub_inv_of_mem_ball ha, circleIntegral.integral_sub_inv_of_mem_ball hb,
        circleIntegral.integral_sub_inv_of_mem_ball h0, add_sub_cancel_right]
      · exact (hint ha).add (hint hb)
      · exact hint h0

/-- Cauchy integral formula on a confocal ellipse for every interior evaluation point. -/
theorem cauchy_integral_ellipse {r : ℝ} (hr : 1 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {w | ellipseRadius w ≤ r + r⁻¹}) {z : ℂ}
    (hz : ellipseRadius z < r + r⁻¹) :
    (∫ t in (0 : ℝ)..(2 * π),
      deriv (ellipsePath r) t * (f (ellipsePath r t) / (ellipsePath r t - z))) =
      2 * π * I * f z := by
  have hr₀ := zero_lt_one.trans hr
  let γ := ellipsePath r
  have hc := continuous_ellipsePath r
  have hd := continuous_deriv_ellipsePath hr₀.ne'
  have hg : Continuous (fun t => dslope f z (γ t)) :=
    (hf.dslope z).continuousOn.comp_continuous hc fun t => (ellipseRadius_ellipsePath hr₀ t).le
  have hi : Continuous (fun t => (γ t - z)⁻¹) :=
    (hc.sub continuous_const).inv₀ fun t => sub_ne_zero.mpr (ellipsePath_ne hr₀ hz t)
  calc
    _ = ∫ t in (0 : ℝ)..(2 * π), deriv γ t * dslope f z (γ t) +
        deriv γ t * (γ t - z)⁻¹ * f z := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [dslope_of_ne _ (ellipsePath_ne hr₀ hz t), slope_def_field]
      dsimp only [γ]
      ring
    _ = _ := by
      dsimp only [γ]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
        integral_ellipse_eq_zero hr.le (hf.dslope z), integral_ellipse_inv hr hz, zero_add]
      · exact (hd.mul hg).intervalIntegrable _ _
      · exact ((hd.mul hi).mul (continuous_const (y := f z))).intervalIntegrable _ _

end Froissart
