module

public import Froissart.EllipseProjection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chebyshev comparison for a Neumann transform

Multiplication of the Cauchy transform by a polynomial of degree n changes
the kernel by a polynomial of degree < n. Orthogonality removes that term.
For Tₙ this gains exponential decay on an ellipse. The remaining absolute
Cauchy integral has only logarithmic growth as the ellipse degenerates.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Set MeasureTheory Polynomial
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- The confocal distance gives a lower bound on the distance from the whole interval. -/
theorem ellipse_clearance (z : ℂ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ellipseRadius z / 2 - 1 ≤ ‖z - (x : ℂ)‖ := by
  have hp := norm_add_le (z - (x : ℂ)) ((x : ℂ) + 1)
  have hm := norm_add_le (z - (x : ℂ)) ((x : ℂ) - 1)
  rw [← add_assoc, sub_add_cancel] at hp
  rw [← add_sub_assoc, sub_add_cancel] at hm
  have he := ellipseRadius_ofReal hx
  unfold ellipseRadius at he ⊢
  linarith

private theorem clamp_center (u : ℝ) :
    ∃ v ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, |x - v| ≤ |x - u| := by
  rcases le_total u (-1) with hu | hu
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
    intro x hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (sub_le_sub_left hu x).trans (le_abs_self _)
  rcases le_total 1 u with hu' | hu'
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    intro x hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub, abs_sub_comm x u]
    exact (sub_le_sub_right hu' x).trans (le_abs_self _)
  exact ⟨u, ⟨hu, hu'⟩, fun _ _ => le_rfl⟩

private theorem log_half_integral {d : ℝ} (hd : 0 < d) {y : ℝ} (hy : d ≤ y)
    (hy' : y ≤ d + 2) :
    (∫ x in d..y, x⁻¹) ≤ Real.log (1 + 2 / d) := by
  have hy0 := hd.trans_le hy
  rw [integral_inv_of_pos hd hy0]
  apply Real.log_le_log (by positivity)
  rw [show 1 + 2 / d = (d + 2) / d by field_simp]
  exact div_le_div_of_nonneg_right hy' hd.le

/-- Integrating through the nearest point on the interval incurs a logarithmic loss. -/
theorem integral_inv_clearance {d v : ℝ} (hd : 0 < d) (hv : v ∈ Icc (-1 : ℝ) 1) :
    (∫ x in (-1 : ℝ)..1, (d + |x - v|)⁻¹) ≤ 2 * Real.log (1 + 2 / d) := by
  have hc : Continuous fun x : ℝ => (d + |x - v|)⁻¹ :=
    (by fun_prop : Continuous fun x : ℝ => d + |x - v|).inv₀ fun x => by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) v)
    (hc.intervalIntegrable v 1), two_mul]
  apply add_le_add
  · calc
      _ = ∫ x in (-1 : ℝ)..v, (d + v - x)⁻¹ := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hv.1] at hx
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub, ← add_sub_assoc]
      _ = ∫ x in d..(d + v - -1), x⁻¹ := by
        simpa only [add_sub_cancel_right] using
          intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) (d + v) (a := -1) (b := v)
      _ ≤ _ := log_half_integral hd (by linarith [hv.1]) (by linarith [hv.2])
  · calc
      _ = ∫ x in v..1, (x + (d - v))⁻¹ := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hv.2] at hx
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), add_sub_left_comm]
      _ = ∫ x in d..(1 + (d - v)), x⁻¹ := by
        simpa only [show v + (d - v) = d by ring] using
          intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) (d - v) (a := v) (b := 1)
      _ ≤ _ := log_half_integral hd (by linarith [hv.2]) (by linarith [hv.1])

/-- Absolute estimate for bounded densities on the cut. -/
theorem norm_half_cauchy_le {z : ℂ} {d : ℝ} (hd : 0 < d) (hzd : d ≤ ellipseRadius z / 2 - 1)
    {P : ℝ → ℂ} (hP : ∀ x ∈ Icc (-1 : ℝ) 1, ‖P x‖ ≤ 1) :
    ‖(1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, P x / (z - x)‖ ≤ 2 * Real.log (1 + 2 / d) := by
  obtain ⟨v, hv, hproj⟩ := clamp_center z.re
  let G := fun x : ℝ => 2 * (d + |x - v|)⁻¹
  have hG : Continuous G := continuous_const.mul
    ((by fun_prop : Continuous fun x : ℝ => d + |x - v|).inv₀ fun x => by positivity)
  have hbound (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : ‖P x / (z - x)‖ ≤ G x := by
    have h₁ := hzd.trans (ellipse_clearance z hx)
    have h₂ : |x - v| ≤ ‖z - (x : ℂ)‖ := by
      refine (hproj x hx).trans ?_
      rw [abs_sub_comm]
      simpa only [sub_re, ofReal_re] using abs_re_le_norm (z - (x : ℂ))
    have hn := hd.trans_le h₁
    rw [norm_div]
    apply (div_le_div_of_nonneg_right (hP x hx) hn.le).trans
    dsimp only [G]
    rw [← div_eq_mul_inv, div_le_div_iff₀ hn (by positivity)]
    linarith
  have hi : ‖∫ x in (-1 : ℝ)..1, P x / (z - x)‖ ≤ ∫ x in (-1 : ℝ)..1, G x :=
    intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (.of_forall fun x hx => hbound x (Ioc_subset_Icc_self hx)) (hG.intervalIntegrable _ _)
  dsimp only [G] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  rw [norm_mul, norm_div, norm_one, norm_ofNat]
  linarith [integral_inv_clearance hd hv]

/-- A polynomial factor of admissible degree can be moved under the Neumann integral.
The hypothesis is precisely orthogonality to the lower-degree difference quotient. -/
theorem neumannQ_mul_poly_of_orthogonal {n : ℕ} {z : ℂ}
    (hz : ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ)) (p : ℂ[X])
    (ho : (∫ x in (-1 : ℝ)..1, (p /ₘ (X - C z)).eval (x : ℂ) * (legendre n x : ℂ)) = 0) :
    p.eval z * neumannQ n z =
      (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, p.eval (x : ℂ) * (legendre n x : ℂ) / (z - x) := by
  have hD : Continuous (fun x : ℝ => (legendre n x : ℂ)) :=
    continuous_ofReal.comp (continuous_legendre n)
  have hZ : ContinuousOn (fun x : ℝ => z - x) (uIcc (-1 : ℝ) 1) :=
    (continuous_const.sub continuous_ofReal).continuousOn
  have hn : ∀ x ∈ uIcc (-1 : ℝ) 1, z - x ≠ (0 : ℂ) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact fun x hx => sub_ne_zero.mpr (hz x hx)
  rw [neumannQ, mul_left_comm, ← intervalIntegral.integral_const_mul]
  apply congrArg (fun w : ℂ => 1 / 2 * w)
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub]
  · refine Eq.trans ?_ ho
    refine intervalIntegral.integral_congr fun x hx => ?_
    have he := congrArg (Polynomial.eval (x : ℂ)) (modByMonic_add_div p (X - C z))
    rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C] at he
    field_simp [hn x hx]
    linear_combination (legendre n x : ℂ) * he
  · exact (continuousOn_const.mul (hD.continuousOn.div hZ hn)).intervalIntegrable
  · exact (((p.continuous.comp continuous_ofReal).mul hD).continuousOn.div hZ hn).intervalIntegrable

/-- A degree-n Chebyshev polynomial is bounded by one on the focal interval. -/
theorem norm_chebyshev_real_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖(Chebyshev.T ℂ n).eval (x : ℂ)‖ ≤ 1 := by
  rw [← Chebyshev.complex_ofReal_eval_T, norm_real, Real.norm_eq_abs,
    ← Real.cos_arccos hx.1 hx.2, Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- A bound valid for all n, with no division by sinh(n α) or by the value of Tₙ. -/
theorem exp_le_norm_chebyshev_ellipse {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (t : ℝ) :
    Real.exp (n * α) ≤ 2 * ‖(Chebyshev.T ℂ n).eval (ellipsePath (Real.exp α) t)‖ + 1 := by
  rw [ellipsePath_cosh, Chebyshev.T_complex_cosh, Int.cast_natCast]
  let z : ℂ := (n : ℂ) * ((α : ℂ) + t * I)
  have hre : z.re = n * α := by simp [z]
  have hb := norm_sub_le (2 * Complex.cosh z) (Complex.exp (-z))
  rw [show 2 * Complex.cosh z - Complex.exp (-z) = Complex.exp z by unfold Complex.cosh; ring,
    norm_mul, norm_ofNat, Complex.norm_exp, Complex.norm_exp, neg_re, hre] at hb
  exact hb.trans (add_le_add le_rfl (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hα))))

end Froissart
