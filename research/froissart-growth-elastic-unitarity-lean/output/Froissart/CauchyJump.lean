module

public import Froissart.CauchyBank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump and real-density boundary formula

A vertical approach computes the jump. The banks already have unrestricted
limits by the Hölder theorem. Rescaling the Poisson integral on the line gives
the coefficient `2πi` and a uniform estimate without a differentiability
assumption on the density.
-/

@[expose] public section

noncomputable section

namespace Froissart.Cauchy

open Filter Metric Set MeasureTheory
open scoped Topology ComplexConjugate

theorem to_upper (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) + y * Complex.I) (𝓝[>] 0) (𝓝[openHalf true] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((show Continuous (fun y : ℝ ↦ (x : ℂ) + y * Complex.I) by
      fun_prop).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  · exact eventually_mem_nhdsWithin.mono fun y hy ↦ by simpa [openHalf] using hy

theorem to_lower (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) - y * Complex.I) (𝓝[>] 0) (𝓝[openHalf false] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((show Continuous (fun y : ℝ ↦ (x : ℂ) - y * Complex.I) by
      fun_prop).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  · exact eventually_mem_nhdsWithin.mono fun y hy ↦ by simpa [openHalf] using hy

private theorem kernel_vertical (x u : ℝ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) * (kernel (x + y * Complex.I) (x + y * u) -
      kernel (x - y * Complex.I) (x + y * u)) =
    (2 * Complex.I) * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hz : ((x : ℂ) + y * Complex.I).im ≠ 0 := by simpa using hy.ne'
  have hw : ((x : ℂ) - y * Complex.I).im ≠ 0 := by simpa using hy.ne'
  have hd : (((x + y * u : ℝ) : ℂ) - (x + y * Complex.I)) *
      (((x + y * u : ℝ) : ℂ) - (x - y * Complex.I)) =
      (y : ℂ) ^ 2 * ((1 + u ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hn : ((1 + u ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold kernel
  rw [inv_sub_inv (denom_ne hz _) (denom_ne hw _), hd, Complex.ofReal_inv]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℝ → E} {μ C : ℝ}

omit [CompleteSpace E] in
/-- Difference at opposite poles, after exact rescaling of the Poisson kernel. -/
theorem vertical_sub (hf : Integrable f) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    transform f (x + y * Complex.I) - transform f (x - y * Complex.I) =
      (2 * Complex.I) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (x + y * u) := by
  let z := (x : ℂ) + y * Complex.I
  let w := (x : ℂ) - y * Complex.I
  let F := fun t ↦ (kernel z t - kernel w t) • f t
  have hz : z.im ≠ 0 := by simpa [z] using hy.ne'
  have hw : w.im ≠ 0 := by simpa [w] using hy.ne'
  have hscale : (∫ t, F t) = ∫ u : ℝ, y • F (x + y * u) := by
    rw [integral_smul, Measure.integral_comp_mul_left (fun v ↦ F (x + v)) y,
        abs_of_pos (inv_pos.mpr hy), smul_smul, mul_inv_cancel₀ hy.ne', one_smul,
        integral_add_left_eq_self]
  calc
    _ = ∫ t, F t := by
      unfold transform F
      rw [← integral_sub (integrable_kernel_smul hf hz) (integrable_kernel_smul hf hw)]
      simp only [sub_smul, z, w]
    _ = _ := by
      rw [hscale, ← integral_smul (2 * Complex.I)]
      apply integral_congr_ae
      refine Eventually.of_forall fun u ↦ ?_
      dsimp only [F,z,w]
      rw [← Complex.coe_smul y, smul_smul, kernel_vertical x u hy, mul_smul, Complex.coe_smul]

private theorem poisson_moment (u μ : ℝ) (hμ : 0 < μ) :
    (1 + u ^ 2)⁻¹ * |u| ^ μ ≤ 2 * envelope μ u := by
  by_cases hu : u = 0
  · simp only [hu, abs_zero, Real.zero_rpow hμ.ne', mul_zero]
    exact mul_nonneg (by norm_num) (envelope_nonneg _ _)
  have hp := abs_pos.mpr hu
  have ha : |u| * (1 + |u|) ≤ 2 * (1 + u ^ 2) := by
    nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  rw [envelope, Real.rpow_sub_one hp.ne', inv_mul_eq_div]
  field_simp
  linarith only [ha]

namespace Regular

/-- Quantitative approximation by the unnormalized Poisson integral, uniform in x. -/
theorem poisson_error (h : Regular f μ C) (x y : ℝ) :
    ‖(∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (x + y * u)) - Real.pi • f x‖ ≤
      (C * |y| ^ μ * 2) * ∫ u, envelope μ u := by
  let D := fun u : ℝ ↦ (1 + u ^ 2)⁻¹ • (f (x + y * u) - f x)
  have hD : ∀ u, ‖D u‖ ≤ C * |y| ^ μ * 2 * envelope μ u := by
    intro u
    have hdist := h.holder (x + y * u) x
    rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at hdist
    have hp : 0 ≤ (1 + u ^ 2)⁻¹ := by positivity
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    calc
      _ ≤ (1 + u ^ 2)⁻¹ * (C * (|y| ^ μ * |u| ^ μ)) :=
        mul_le_mul_of_nonneg_left hdist hp
      _ = C * |y| ^ μ * ((1 + u ^ 2)⁻¹ * |u| ^ μ) := by ring
      _ ≤ _ := by
        rw [mul_assoc (C * |y| ^ μ)]
        exact mul_le_mul_of_nonneg_left (poisson_moment u μ h.pos)
          (mul_nonneg h.nonneg (by positivity))
  have hc : Continuous D := by
    have hf := h.continuous
    unfold D
    fun_prop (disch := intro; positivity)
  have hb := (integrable_envelope h.pos h.lt_one).const_mul (C * |y| ^ μ * 2)
  have hi : Integrable D := hb.mono' hc.aestronglyMeasurable (Eventually.of_forall hD)
  have he : (∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (x + y * u)) =
      (∫ u, D u) + Real.pi • f x := by
    have hi' := integrable_inv_one_add_sq.smul_const (f x)
    have ht := integral_add hi hi'
    rw [integral_smul_const, integral_univ_inv_one_add_sq] at ht
    simpa only [D, smul_sub, sub_add_cancel] using ht
  rw [he, add_sub_cancel_right, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hb (Eventually.of_forall hD)

theorem poisson_limit (h : Regular f μ C) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (x + y * u))
      (𝓝[>] 0) (𝓝 (Real.pi • f x)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (h.poisson_error x) ?_)
  have ht := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (a := 0) tendsto_id).abs
  simpa only [id_eq, abs_zero, Real.zero_rpow h.pos.ne', mul_zero, zero_mul] using!
    (((ht.rpow_const (Or.inr h.pos.le)).const_mul C).mul_const 2).mul_const
      (∫ u, envelope μ u)

/-- Upper minus lower bank, on the entire real axis, for a Banach-valued density. -/
theorem bank_jump (h : Regular f μ C) (x : ℝ) :
    bank f true x - bank f false x = (2 * Real.pi * Complex.I : ℂ) • f x := by
  have h₁ := (h.limit true (real_side true x)).comp (to_upper x)
  have h₂ := (h.limit false (real_side false x)).comp (to_lower x)
  have ht := (h.poisson_limit x).const_smul (2 * Complex.I)
  rw [← Complex.coe_smul Real.pi, smul_smul,
    show (2 * Complex.I) * Real.pi = (2 * Real.pi * Complex.I : ℂ) by ring] at ht
  apply tendsto_nhds_unique (h₁.sub h₂)
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ hy ↦
    (vertical_sub h.integral x hy).symm)

end Regular

theorem transform_star {g : ℝ → ℂ} (hr : ∀ x, star (g x) = g x) (z : ℂ) :
    transform g (star z) = star (transform g z) := by
  change (∫ x, kernel (conj z) x * g x) = conj (∫ x, kernel z x * g x)
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hrg : conj (g x) = g x := hr x
  simp only [kernel, map_mul, map_inv₀, map_sub, Complex.conj_ofReal, hrg]

namespace Regular

variable {g : ℝ → ℂ}

theorem bank_star (h : Regular g μ C) (hr : ∀ x, star (g x) = g x) (x : ℝ) :
    bank g false x = star (bank g true x) := by
  have h₁ := (h.limit true (real_side true x)).comp (to_upper x)
  have h₂ := (h.limit false (real_side false x)).comp (to_lower x)
  refine tendsto_nhds_unique h₂ (h₁.star.congr' (Eventually.of_forall fun y ↦ ?_))
  change star (transform g (x + y * Complex.I)) = transform g (x - y * Complex.I)
  rw [← transform_star hr]
  simp [sub_eq_add_neg]

theorem bank_im (h : Regular g μ C) (hr : ∀ x, star (g x) = g x) (x : ℝ) :
    (bank g true x).im = Real.pi * (g x).re := by
  have hj := congrArg Complex.im (h.bank_jump x)
  rw [h.bank_star hr x] at hj
  simp [smul_eq_mul] at hj
  linarith

end Regular
end Froissart.Cauchy
