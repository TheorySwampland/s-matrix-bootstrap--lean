module

public import Froissart.SeedGaussianReal
public import Froissart.BoundaryParametric
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reciprocal Gaussian on the right half-plane

The real identity uses the reciprocal shift and its involution. A single
Gaussian dominates the complex family on the entire right half-plane.
The identity theorem then gives the principal-root formula without any
contour rotation.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Real Topology ComplexOrder

namespace Froissart.SeedGaussian

def integrand (n : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-((n : ℂ)^2 * (x : ℂ)^2) - z / (4 * (x : ℂ)^2))

variable {n b : ℝ} {z : ℂ}

/-- The positive real identity, retaining the endpoint b = 0. -/
theorem integral_real (hn : 0 < n) (hb : 0 ≤ b) :
    (∫ x : ℝ in Ioi 0, Real.exp (-(n^2 * x^2) - b / (4 * x^2))) =
      √π / (2*n) * Real.exp (-n * √b) := by
  have hscale : √(π / n^2) / 2 = √π / (2*n) := by
    rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_sq hn.le,div_div,mul_comm n 2]
  rcases hb.eq_or_lt with hb|hb
  · subst b
    simpa only [zero_div,sub_zero,Real.sqrt_zero,mul_zero,Real.exp_zero,mul_one,neg_mul]
      using (integral_gaussian_Ioi (n^2)).trans hscale
  let q := √b / (2*n)
  have hq : 0 < q := div_pos (Real.sqrt_pos.mpr hb) (by positivity)
  have complete (x y : ℝ) (hx : 0 < x) :
      -(n^2 * x^2) - y^2 / (4 * x^2) =
        -n * y + -(n^2) * (x - y / (2*n) / x)^2 := by
    field_simp
    <;> ring
  have he (x : ℝ) (hx : x ∈ Ioi 0) :
      Real.exp (-(n^2 * x^2) - b / (4 * x^2)) =
        Real.exp (-n * √b) * Real.exp (-(n^2) * (x - q / x)^2) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by
      simpa only [q,Real.sq_sqrt hb.le] using complete x (√b) hx)
  obtain ⟨_,hG⟩ := gaussian_reciprocal (pow_pos hn 2) hq
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,hG,hscale,mul_comm]

/-- Reduction to the real identity uses only the nonnegative real branch. -/
theorem integral_ofReal (hn : 0 < n) (hb : 0 ≤ b) :
    (∫ x in Ioi (0 : ℝ), integrand n (b : ℂ) x) =
      (Real.sqrt Real.pi : ℂ) / (2*(n : ℂ)) * Complex.exp (-(n : ℂ) * Complex.sqrt (b : ℂ)) := by
  have he : integrand n (b : ℂ) =
      fun x : ℝ => (Real.exp (-(n^2 * x^2) - b / (4 * x^2)) : ℂ) := by
    funext x
    rw [integrand,Complex.ofReal_exp]
    push_cast
    <;> rfl
  rw [he,integral_complex_ofReal,integral_real hn hb,
    Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hb),Complex.ofReal_re]
  push_cast
  <;> rfl

theorem norm_integrand (n : ℝ) (z : ℂ) (x : ℝ) :
    ‖integrand n z x‖ = Real.exp (-(n^2 * x^2) - z.re / (4 * x^2)) := by
  rw [integrand,Complex.norm_exp,Complex.sub_re,Complex.neg_re,
    show (n : ℂ)^2 * (x : ℂ)^2 = ((n^2 * x^2 : ℝ) : ℂ) by push_cast <;> rfl,
    show 4 * (x : ℂ)^2 = ((4 * x^2 : ℝ) : ℂ) by push_cast <;> rfl,
    Complex.ofReal_re,Complex.div_ofReal_re]

theorem norm_le (n : ℝ) (hz : 0 ≤ z.re) (x : ℝ) :
    ‖integrand n z x‖ ≤ Real.exp (-(n^2) * x^2) := by
  rw [norm_integrand,Real.exp_le_exp,neg_mul]
  exact sub_le_self _ (div_nonneg hz (by positivity))

theorem measurable (n : ℝ) (z : ℂ) : Measurable (integrand n z) := by
  unfold integrand
  fun_prop

theorem integrable_of_nonneg (hn : 0 < n) (hz : 0 ≤ z.re) :
    IntegrableOn (integrand n z) (Ioi (0 : ℝ)) :=
  Integrable.mono' (integrable_exp_neg_mul_sq (pow_pos hn 2)).integrableOn
    (measurable n z).aestronglyMeasurable (ae_of_all _ (norm_le n hz))

theorem integrable (hn : 0 < n) (hz : 0 < z.re) :
    IntegrableOn (integrand n z) (Ioi (0 : ℝ)) :=
  integrable_of_nonneg hn hz.le

private theorem open_half : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The local domination neighbourhood can be the entire open half-plane. -/
theorem analytic_integral (hn : 0 < n) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ x in Ioi (0 : ℝ), integrand n z x)
      {z : ℂ | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ open_half
  refine Complex.differentiableOn_integral_of_locally_dominated
    (μ := volume.restrict (Ioi (0 : ℝ))) (Φ := integrand n) open_half
    (fun w _ => (measurable n w).aestronglyMeasurable) ?_ ?_
  · refine ae_of_all _ fun x => ?_
    have h : Differentiable ℂ (fun w : ℂ =>
        -((n : ℂ)^2 * (x : ℂ)^2) - w / (4 * (x : ℂ)^2)) :=
      (differentiable_const _).sub (differentiable_id.div_const _)
    exact h.cexp.differentiableOn
  intro w hw
  refine ⟨_,open_half.mem_nhds hw,fun x : ℝ => Real.exp (-(n^2) * x^2),
    (integrable_exp_neg_mul_sq (pow_pos hn 2)).integrableOn,?_⟩
  exact ae_of_all _ fun x v hv => norm_le n (show 0 < v.re from hv).le x

private theorem analytic_value (n : ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ =>
      (Real.sqrt Real.pi : ℂ) / (2*(n : ℂ)) * Complex.exp (-(n : ℂ) * Complex.sqrt z))
      {z : ℂ | 0 < z.re} := by
  have h : DifferentiableOn ℂ Complex.sqrt {z : ℂ | 0 < z.re} :=
    Complex.differentiableOn_sqrt.mono fun _ hz => Or.inl hz
  exact ((h.const_mul (-(n : ℂ))).cexp.const_mul _).analyticOnNhd open_half

/-- The Laplace identity for every positive real frequency and every
complex z with positive real part. The square root is principal. -/
theorem integral (hn : 0 < n) (hz : 0 < z.re) :
    (∫ x in Ioi (0 : ℝ), integrand n z x) =
      (Real.sqrt Real.pi : ℂ) / (2*(n : ℂ)) * Complex.exp (-(n : ℂ) * Complex.sqrt z) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa only [Complex.ofReal_one] using
        ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (1 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_one.mpr (mem_Ioi.mp ht).ne'
  refine (analytic_integral hn).eqOn_of_preconnected_of_frequently_eq (analytic_value n)
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ {w : ℂ | 0 < w.re} by simp) ?_ hz
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_ofReal hn (zero_le_one.trans (mem_Ioi.mp ht).le)

end Froissart.SeedGaussian
