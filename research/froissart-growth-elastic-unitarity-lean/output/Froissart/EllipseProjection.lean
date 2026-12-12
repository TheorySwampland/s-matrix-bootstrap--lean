/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
Adapted for Atlas 61 from lean-DLMF 6f0bc494, AnalyticNeumannExpansion.lean,
lines 325–440. See vendor/DLMF.LICENSE. Replaced the polynomial and Q conventions,
the ellipse path and Cauchy formula. Removed the coefficient normalization.
-/
module

public import Froissart.Ellipse
public import Froissart.Neumann
public import Froissart.BoundaryWave
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Legendre contour projection in Atlas normalization

The contour integral is πi times the raw Legendre moment. No external
assumption on a choice of Q branch or on interchange of integrals is required.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Set MeasureTheory
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Fubini applies to the weighted Neumann kernel on the compact product. -/
private theorem integral_neumann_kernel_swap {f : ℂ → ℂ} {r : ℝ}
    (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z ≤ r + r⁻¹}) (n : ℕ) :
    let F (t x : ℝ) := f (ellipsePath r t) *
      (legendre n x : ℂ) / (ellipsePath r t - (x : ℂ)) *
      deriv (ellipsePath r) t
    (∫ t in (0 : ℝ)..(2 * π), ∫ x in (-1 : ℝ)..1, F t x) =
      ∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * π), F t x := by
  let T := 2 * π
  let γ := ellipsePath r
  let P (x : ℝ) := (legendre n x : ℂ)
  let K := Icc (0 : ℝ) T
  let J := Icc (-1 : ℝ) 1
  let U := {z : ℂ | ellipseRadius z ≤ r + r⁻¹}
  let F (t x : ℝ) := f (γ t) * P x / (γ t - (x : ℂ)) * deriv γ t
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hγU : MapsTo γ K U :=
    fun t _ => (ellipseRadius_ellipsePath (zero_lt_one.trans hr) t).le
  have hγc := continuous_ellipsePath r
  have hfg : ContinuousOn (fun t => f (γ t)) K := hf.continuousOn.comp hγc.continuousOn hγU
  have hP : Continuous P := continuous_ofReal.comp (continuous_legendre n)
  have hdγ := continuous_deriv_ellipsePath (zero_lt_one.trans hr).ne'
  have hprod : ContinuousOn (Function.uncurry F) (K ×ˢ J) := by
    dsimp only [F, Function.uncurry]
    have hp : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (K ×ˢ J) K := fun _ hz => hz.1
    refine (((hfg.comp continuous_fst.continuousOn hp).mul
      (hP.comp continuous_snd).continuousOn).div ?_ ?_).mul
      (hdγ.comp continuous_fst).continuousOn
    · exact ((hγc.comp continuous_fst).sub (continuous_ofReal.comp continuous_snd)).continuousOn
    · intro p hp
      exact sub_ne_zero.mpr (ellipsePath_ne_ofReal hr hp.2 p.1)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hprod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  dsimp only
  change (∫ t in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, F t x) =
    ∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..T, F t x
  simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_integral_swap hi

/-- Cauchy’s formula computes the inner contour integral of the Neumann kernel. -/
private theorem integral_neumann_kernel {f : ℂ → ℂ} {r : ℝ}
    (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z ≤ r + r⁻¹})
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    let γ := ellipsePath r
    let P := (legendre n x : ℂ)
    (∫ t in (0 : ℝ)..(2 * π), f (γ t) * P / (γ t - (x : ℂ)) * deriv γ t) =
      (2 * π * I) * (f x * P) := by
  let γ := ellipsePath r
  let P := (legendre n x : ℂ)
  have H := cauchy_integral_ellipse hr hf
    ((ellipseRadius_ofReal hx).trans_lt (ellipse_sum_gt_two hr))
  calc
    _ = (∫ t in (0 : ℝ)..(2 * π), deriv γ t * (f (γ t) / (γ t - (x : ℂ)))) * P := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun t _ => by ring
    _ = _ := by rw [H]; ring

/-- The exact raw moment without a factor n+1/2. -/
theorem ellipseProjection {f : ℂ → ℂ} {r : ℝ} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z ≤ r + r⁻¹}) (n : ℕ) :
    (∫ t : ℝ in 0..(2 * π),
      f (ellipsePath r t) * neumannQ n (ellipsePath r t) * deriv (ellipsePath r) t) =
      π * I * ∫ x in (-1 : ℝ)..1, f x * (legendre n x : ℂ) := by
  let T := 2 * π
  let γ := ellipsePath r
  let P (x : ℝ) := (legendre n x : ℂ)
  let F (t x : ℝ) := f (γ t) * P x / (γ t - (x : ℂ)) * deriv γ t
  let c : ℂ := 2 * π * I
  have houter (t : ℝ) :
      f (γ t) * neumannQ n (γ t) * deriv γ t =
        (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, F t x := by
    rw [neumannQ]
    calc
      _ = (1 / 2 : ℂ) * (f (γ t) *
          (∫ x in (-1 : ℝ)..1, P x / (γ t - (x : ℂ))) * deriv γ t) := by ring
      _ = _ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
        exact congrArg (fun w : ℂ => 1 / 2 * w)
          (intervalIntegral.integral_congr fun x _ => by dsimp only [F]; ring)
  have htotal : (∫ t in (0 : ℝ)..T, f (γ t) * neumannQ n (γ t) * deriv γ t) =
       (1 / 2 : ℂ) * (c * ∫ x in (-1 : ℝ)..1, f x * P x) := by
    calc
      _ = (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, F t x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => houter t
      _ = _ := by
        have hI : (∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..T, F t x) =
            ∫ x in (-1 : ℝ)..1, c * (f x * P x) := by
          refine intervalIntegral.integral_congr fun x hx =>
            integral_neumann_kernel hr hf n ?_
          rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have hswap : (∫ t in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, F t x) =
          ∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..T, F t x :=
          integral_neumann_kernel_swap hr hf n
        rw [hswap, hI, intervalIntegral.integral_const_mul]
  rw [htotal]
  dsimp only [c, P]
  ring

end Froissart
