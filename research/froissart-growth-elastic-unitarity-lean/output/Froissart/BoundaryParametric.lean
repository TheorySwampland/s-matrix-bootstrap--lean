/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphy of locally dominated parameter integrals

Adapted from lean-DLMF 6f0bc494, DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean.
The excerpt retains the several-variable Cauchy estimate and the parametric integral
through Complex.differentiableOn_integral_of_locally_dominated. The old scalar
smulRightL is now named StrongDual.smulRightL. See vendor/DLMF.LICENSE.
-/

public section

open Filter Metric MeasureTheory Set
open scoped Topology

noncomputable section

namespace Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Cauchy's estimate for the derivative of a holomorphic function of several complex variables:
if `f` is holomorphic on `ball x r` and bounded there by `M`, then `‖Df(x)‖ ≤ M / r`. -/
theorem norm_fderiv_le_of_forall_mem_ball_norm_le {f : E → F} {x : E} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball x r)) (hM : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self hr))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hr.le) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hfx : HasFDerivAt f (fderiv ℂ f x) x :=
    (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasFDerivAt
  -- the restriction to the complex line through `x` in direction `v`
  set g : ℂ → F := fun t => f (x + t • v) with hg
  have hmaps : ∀ {s : ℝ}, s < r → ∀ t ∈ closedBall (0 : ℂ) (s / ‖v‖), x + t • v ∈ ball x r := by
    intro s hs t ht
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ s / ‖v‖ * ‖v‖ := by gcongr
      _ = s := div_mul_cancel₀ _ hv0.ne'
      _ < r := hs
  have hline : HasFDerivAt (fun t : ℂ => x + t • v)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0 :=
    ((hasFDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hg0 : HasDerivAt g (fderiv ℂ f x v) 0 := by
    have := (show HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) by simpa using hfx).comp
      (0 : ℂ) hline
    show HasDerivAt (f ∘ fun t : ℂ => x + t • v) _ 0
    simpa using this.hasDerivAt
  have key : ∀ s, 0 < s → s < r → ‖fderiv ℂ f x v‖ ≤ M / s * ‖v‖ := by
    intro s hs0 hsr
    have hR : 0 < s / ‖v‖ := div_pos hs0 hv0
    have hd : DiffContOnCl ℂ g (ball (0 : ℂ) (s / ‖v‖)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hR.ne']
      intro t ht
      have hmem := hmaps hsr t ht
      exact ((hf.differentiableAt (isOpen_ball.mem_nhds hmem)).comp t
        ((differentiableAt_const x).add
          (differentiableAt_id.smul_const v))).differentiableWithinAt
    have hC : ∀ t ∈ sphere (0 : ℂ) (s / ‖v‖), ‖g t‖ ≤ M := fun t ht =>
      hM _ (hmaps hsr t (sphere_subset_closedBall ht))
    have := norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hC
    rw [hg0.deriv] at this
    calc ‖fderiv ℂ f x v‖ ≤ M / (s / ‖v‖) := this
      _ = M / s * ‖v‖ := by field_simp
  -- let `s ↑ r`
  have ht : Tendsto (fun s : ℝ => M / s * ‖v‖) (𝓝[<] r) (𝓝 (M / r * ‖v‖)) :=
    ((tendsto_const_nhds.div tendsto_id hr.ne').mul_const _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs using key s hs.1 hs.2

/-- On `ball x r`, a function holomorphic and bounded by `M` on `ball x (2 r)` has derivative
bounded by `M / r`. -/
theorem norm_fderiv_le_of_mem_ball_of_ball_two_mul {f : E → F} {x y : E} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball x (2 * r))) (hM : ∀ z ∈ ball x (2 * r), ‖f z‖ ≤ M)
    (hy : y ∈ ball x r) : ‖fderiv ℂ f y‖ ≤ M / r := by
  have hsub : ball y r ⊆ ball x (2 * r) := by
    intro z hz
    rw [mem_ball] at hz hy ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ < r + r := add_lt_add hz hy
      _ = 2 * r := by ring
  exact norm_fderiv_le_of_forall_mem_ball_norm_le hr (hf.mono hsub) fun z hz => hM z (hsub hz)

/-! ### Parametric integrals -/

section Integral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A continuous linear map on a finite-dimensional space is the sum of the rank-one maps given by
its values on a basis. -/
theorem _root_.ContinuousLinearMap.eq_sum_smulRight_basis [FiniteDimensional ℂ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (L : E →L[ℂ] F) :
    L = ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (L (b i)) := by
  ext y
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  nth_rewrite 1 [← b.sum_repr y]
  rw [map_sum]
  simp only [map_smul]

/-- The derivative in a finite-dimensional complex parameter of an almost everywhere
differentiable family of strongly measurable functions is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_fderiv_param [FiniteDimensional ℂ E] {Φ : E → α → F} {x : E}
    {U : Set E} (hU : U ∈ 𝓝 x) (hmeas : ∀ y ∈ U, AEStronglyMeasurable (Φ y) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableAt ℂ (Φ · a) x) :
    AEStronglyMeasurable (fun a => fderiv ℂ (Φ · a) x) μ := by
  classical
  -- directional derivatives are a.e. limits of difference quotients
  have hdir : ∀ v : E, AEStronglyMeasurable (fun a => fderiv ℂ (Φ · a) x v) μ := by
    intro v
    set q : ℂ → α → F := fun t a =>
      if x + t • v ∈ U then t⁻¹ • (Φ (x + t • v) a - Φ x a) else 0 with hq
    have hxU : x ∈ U := mem_of_mem_nhds hU
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ)) (f := q) (fun t => ?_) ?_
    · by_cases ht : x + t • v ∈ U
      · simp only [hq, ht, ite_true]
        exact ((hmeas _ ht).sub (hmeas x hxU)).const_smul _
      · simp only [hq, ht, ite_false]
        exact aestronglyMeasurable_const
    · filter_upwards [hdiff] with a ha
      have hline : HasDerivAt (fun t : ℂ => Φ (x + t • v) a) (fderiv ℂ (Φ · a) x v) 0 := by
        have h1 : HasFDerivAt (fun t : ℂ => x + t • v)
            ((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0 :=
          ((hasFDerivAt_id (0 : ℂ)).smul_const v).const_add x
        have := (show HasFDerivAt (Φ · a) (fderiv ℂ (Φ · a) x) (x + (0 : ℂ) • v) by
          simpa using ha.hasFDerivAt).comp (0 : ℂ) h1
        show HasDerivAt ((Φ · a) ∘ fun t : ℂ => x + t • v) _ 0
        simpa using this.hasDerivAt
      have hsl := hline.tendsto_slope_zero
      simp only [zero_add, zero_smul, add_zero] at hsl
      refine hsl.congr' ?_
      have hev : ∀ᶠ t in 𝓝 (0 : ℂ), x + t • v ∈ U := by
        have hc : Continuous fun t : ℂ => x + t • v := by fun_prop
        have := hc.continuousAt (x := 0) (by simpa using hU)
        exact this
      filter_upwards [nhdsWithin_le_nhds hev] with t ht
      simp only [hq, ht, ite_true]
  set b := Module.finBasis ℂ E
  have heq : (fun a => fderiv ℂ (Φ · a) x) = fun a =>
      ∑ i, StrongDual.smulRightL ℂ E F (LinearMap.toContinuousLinearMap (b.coord i))
        (fderiv ℂ (Φ · a) x (b i)) := by
    funext a
    conv_lhs => rw [ContinuousLinearMap.eq_sum_smulRight_basis b (fderiv ℂ (Φ · a) x)]
    rfl
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (hdir (b i))

/-- Local integrable domination controls the parameter derivative and permits its integration. -/
private theorem integrable_fderiv_and_hasFDerivAt_integral [FiniteDimensional ℂ E]
    {Φ : E → α → F} {U : Set E} (hU : IsOpen U)
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (Φ x) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (Φ · a) U)
    (hdom : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ g : α → ℝ, Integrable g μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ V, ‖Φ y a‖ ≤ g a)
    {x : E} (hx : x ∈ U) :
    Integrable (fun a => fderiv ℂ (Φ · a) x) μ ∧
      HasFDerivAt (fun x => ∫ a, Φ x a ∂μ) (∫ a, fderiv ℂ (Φ · a) x ∂μ) x := by
  obtain ⟨V, hV, g, hg, hle⟩ := hdom x hx
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV (hU.mem_nhds hx))
  set r := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  have h2r : 2 * r = ε := by rw [hr]; ring
  have hball : ball x (2 * r) ⊆ V ∩ U := h2r ▸ hεsub
  have hsU : ball x r ⊆ U := fun y hy => (hball (ball_subset_ball (by linarith) hy)).2
  have hxV : x ∈ V := (hball (mem_ball_self (by linarith))).1
  have hint : Integrable (Φ x) μ :=
    hg.mono' (hmeas x hx) (by filter_upwards [hle] with a ha using ha x hxV)
  have hderiv : ∀ᵐ a ∂μ, ∀ y ∈ ball x r, HasFDerivAt (Φ · a) (fderiv ℂ (Φ · a) y) y := by
    filter_upwards [hdiff] with a ha y hy
    exact (ha.differentiableAt (hU.mem_nhds (hsU hy))).hasFDerivAt
  have hbound : ∀ᵐ a ∂μ, ∀ y ∈ ball x r, ‖fderiv ℂ (Φ · a) y‖ ≤ g a / r := by
    filter_upwards [hdiff, hle] with a ha hla y hy
    exact norm_fderiv_le_of_mem_ball_of_ball_two_mul hr0 (ha.mono fun z hz => (hball hz).2)
      (fun z hz => hla z (hball hz).1) hy
  have hF'meas : AEStronglyMeasurable (fun a => fderiv ℂ (Φ · a) x) μ :=
    aestronglyMeasurable_fderiv_param (hU.mem_nhds hx) hmeas
      (by filter_upwards [hdiff] with a ha using ha.differentiableAt (hU.mem_nhds hx))
  have hFmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (Φ y) μ := by
    filter_upwards [hU.mem_nhds hx] with y hy using hmeas y hy
  have hint' : Integrable (fun a => fderiv ℂ (Φ · a) x) μ :=
    (hg.div_const r).mono' hF'meas (by
      filter_upwards [hbound] with a ha using ha x (mem_ball_self hr0))
  refine ⟨hint', ?_⟩
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x hr0) hFmeas hint
    hF'meas hbound (hg.div_const r) hderiv)

/-- The parameter derivative of a locally dominated holomorphic family is integrable. -/
theorem integrable_fderiv_of_locally_dominated [FiniteDimensional ℂ E]
    {Φ : E → α → F} {U : Set E} (hU : IsOpen U)
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (Φ x) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (Φ · a) U)
    (hdom : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ g : α → ℝ, Integrable g μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ V, ‖Φ y a‖ ≤ g a)
    {x : E} (hx : x ∈ U) :
    Integrable (fun a => fderiv ℂ (Φ · a) x) μ :=
  (integrable_fderiv_and_hasFDerivAt_integral hU hmeas hdiff hdom hx).1

/-- The Fréchet derivative of a locally dominated holomorphic integral is the integral of the
derivatives. -/
theorem hasFDerivAt_integral_of_locally_dominated [FiniteDimensional ℂ E]
    {Φ : E → α → F} {U : Set E} (hU : IsOpen U)
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (Φ x) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (Φ · a) U)
    (hdom : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ g : α → ℝ, Integrable g μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ V, ‖Φ y a‖ ≤ g a)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun x => ∫ a, Φ x a ∂μ) (∫ a, fderiv ℂ (Φ · a) x ∂μ) x :=
  (integrable_fderiv_and_hasFDerivAt_integral hU hmeas hdiff hdom hx).2

/-- A parametric integral of functions holomorphic in a finite-dimensional complex parameter,
dominated near every point by an integrable function, is holomorphic. -/
theorem differentiableOn_integral_of_locally_dominated [FiniteDimensional ℂ E]
    {Φ : E → α → F} {U : Set E} (hU : IsOpen U)
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (Φ x) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (Φ · a) U)
    (hdom : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ g : α → ℝ, Integrable g μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ V, ‖Φ y a‖ ≤ g a) :
    DifferentiableOn ℂ (fun x => ∫ a, Φ x a ∂μ) U := by
  intro x hx
  have h := hasFDerivAt_integral_of_locally_dominated hU hmeas hdiff hdom hx
  exact h.differentiableAt.differentiableWithinAt

end Integral

end Complex
