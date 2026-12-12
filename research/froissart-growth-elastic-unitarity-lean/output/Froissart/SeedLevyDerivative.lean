module

public import Froissart.SeedLevyTransform
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact first moment and slope of the exponential variant

Tilting the positive measure by exp(tr) moves a to a-t. In particular the
derivatives of the Laplace kernel near zero are dominated by r exp(ar/2),
whose integrability follows from the half-parameter first moment.
-/

@[expose] public section

noncomputable section

open Real Filter MeasureTheory Set
open scoped Topology

namespace Froissart.SeedLevy

variable {a t : ℝ} {n : ℕ}

theorem tilted_radius (ht : t < a) (hn : 1 ≤ n) :
    Integrable (fun r ↦ Real.exp (t*r) * r) (μ a n) := by
  have hi := (integrable_iff (a-t) n (f := fun r : ℝ ↦ r) continuous_id').mp
    (integrable_radius (sub_pos.mpr ht) hn)
  apply (integrable_iff a n (f := fun r ↦ Real.exp (t*r) * r) (by fun_prop)).mpr
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro x _
  simp only [smul_eq_mul,density]
  rw [show -(n:ℝ)^2*x^2 - (a-t)*radius x =
    (-(n:ℝ)^2*x^2 - a*radius x) + t*radius x by ring, Real.exp_add]
  ring

/-- Differentiation under the integral requires only the tilt at a/2. -/
theorem laplace_deriv_zero (ha : 0 < a) (hn : 1 ≤ n) :
    HasDerivAt (fun ξ : ℂ ↦ W a ξ ^ n) ((∫ r : ℝ, r ∂μ a n : ℝ) : ℂ) 0 := by
  let S := {ξ : ℂ | ξ.re < a/2}
  have hS : S ∈ 𝓝 (0:ℂ) :=
    (isOpen_lt Complex.continuous_re (continuous_const (y := a/2))).mem_nhds (by
      change (0:ℂ).re < a/2
      simpa only [Complex.zero_re] using half_pos ha)
  let F := fun (ξ : ℂ) (r : ℝ) ↦ Complex.exp (ξ*r)
  let G := fun (ξ : ℂ) (r : ℝ) ↦ Complex.exp (ξ*r) * r
  have hd : HasDerivAt (fun ξ ↦ ∫ r, F ξ r ∂μ a n) (∫ r, G 0 r ∂μ a n) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun r ↦ Real.exp (a/2*r)*r) hS
      (Eventually.of_forall fun ξ ↦ (show Continuous (F ξ) by unfold F; fun_prop).aestronglyMeasurable)
      (laplace_integrable hn (a := a) (ξ := 0) (by simpa using ha))
      (show Continuous (G 0) by unfold G; fun_prop).aestronglyMeasurable
      ?_ (tilted_radius (half_lt_self ha) hn) ?_).2
    · refine (ae_pos a n).mono fun r hr ξ hξ ↦ ?_
      have hξ₀ : ξ.re < a/2 := hξ
      unfold G
      rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,
        sub_zero,Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hξ₀.le hr.le)) hr.le
    · refine Eventually.of_forall fun r ξ _ ↦ ?_
      simpa only [F,G,one_mul] using ((hasDerivAt_id' ξ).mul_const (r:ℂ)).cexp
  have he : (∫ r, G 0 r ∂μ a n) = ((∫ r : ℝ, r ∂μ a n : ℝ) : ℂ) := by
    simp only [G,zero_mul,Complex.exp_zero,one_mul]
    exact integral_complex_ofReal (f := fun r : ℝ => r)
  rw [he] at hd
  refine hd.congr_of_eventuallyEq ?_
  exact (eventually_mem_set.mpr hS).mono fun ξ hξ ↦
    (laplace hn ((show ξ.re < a/2 from hξ).trans (half_lt_self ha))).symm

theorem first_moment_eq (ha : 0 < a) (hn : 1 ≤ n) :
    (∫ r : ℝ, r ∂μ a n) = Real.exp (-(n:ℝ)*Real.sqrt a) * ((n:ℝ)/(2*Real.sqrt a)) :=
  Complex.ofReal_injective ((laplace_deriv_zero ha hn).unique (W_pow_deriv ha n))

end Froissart.SeedLevy
