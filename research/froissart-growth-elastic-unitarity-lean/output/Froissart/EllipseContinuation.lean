/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in vendor/DLMF.LICENSE.
Parts adapted from lean-DLMF commit 6f0bc494, DLMF/Legendre/Sums.lean
(lines 372–410, 695–715, 742–806, 826–837) and AnalyticNeumannExpansion.lean
(lines 479–643). Adjusted the polynomial and contour conventions, used
TauCeti's Laplace integral and the Neumann Q on both real exteriors, and
derived the uniform estimate from the Chebyshev majorant.
-/
module

public import Froissart.EllipseBound
public import Froissart.Resolvent
import Froissart.RateMarkov
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Legendre expansion and continuation of the absorptive data

A uniform Heine expansion on separated confocal ellipses gives the expansion
of any analytic angular trace. The coefficient conversion and continuation
use the original Atlas interval and partial-wave normalization.
-/

@[expose] public section

noncomputable section

/-! ## Complex Legendre polynomials on confocal ellipses -/

namespace Froissart

open Complex Polynomial Set
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- The complex polynomial restricting to the Atlas Legendre polynomial. -/
def legendreC (n : ℕ) (z : ℂ) : ℂ :=
  ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)

theorem legendreC_ofReal (n : ℕ) (x : ℝ) : legendreC n x = (legendre n x : ℂ) :=
  (legendre_coe n x).symm

@[simp] theorem legendreC_zero (z : ℂ) : legendreC 0 z = 1 := by
  simp [legendreC]

@[simp] theorem legendreC_one (z : ℂ) : legendreC 1 z = z := by
  simp only [legendreC, shiftedLegendre_one, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, eval_sub, eval_one, eval_mul,
    eval_ofNat, eval_X]
  ring

theorem legendreC_recurrence (n : ℕ) (z : ℂ) :
    ((n : ℂ) + 2) * legendreC (n + 2) z =
      (2 * n + 3) * z * legendreC (n + 1) z - (n + 1) * legendreC n z := by
  have h := TauCeti.shiftedLegendre_eval₂_succ_succ n ((1 - z) / 2)
  rw [show 1 - 2 * ((1 - z) / 2) = z by ring] at h
  simpa only [legendreC, eval₂_eq_eval_map] using h

/-- At real arguments to the right of the segment the polynomials dominate one. -/
theorem one_le_legendre {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ legendre n x := by
  suffices ∀ m, 1 ≤ legendre m x ∧ legendre m x ≤ legendre (m + 1) x from (this n).1
  intro m
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    have hh := ih.1.trans ih.2
    refine ⟨hh, ?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) + 2 by positivity)
    rw [show m.succ + 1 = m + 2 by rfl, legendre_recurrence]
    change ((m : ℝ) + 2) * legendre (m + 1) x ≤ _
    have h₁ := mul_nonneg (show 0 ≤ 2 * (m : ℝ) + 3 by positivity)
      (mul_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans hh))
    have h₂ := mul_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity) (sub_nonneg.mpr ih.2)
    linarith only [h₁, h₂]

/-- A choice of the external root of the Joukowski equation. -/
theorem exists_joukowski_root (z : ℂ) :
    ∃ w : ℂ, w ^ 2 = z ^ 2 - 1 ∧ 1 ≤ ‖z + w‖ ∧ joukowski (z + w) = z := by
  have hs : ∃ w : ℂ, w ^ 2 = z ^ 2 - 1 ∧ 1 ≤ ‖z + w‖ := by
    set s : ℂ := (z ^ 2 - 1) ^ ((2 : ℕ)⁻¹ : ℂ)
    have hs2 : s ^ 2 = z ^ 2 - 1 := cpow_nat_inv_pow _ two_ne_zero
    have hprod : (z + s) * (z - s) = 1 := by linear_combination -hs2
    by_cases h : 1 ≤ ‖z + s‖
    · exact ⟨s, hs2, h⟩
    refine ⟨-s, by rw [neg_sq, hs2], ?_⟩
    have hn := congrArg norm hprod
    rw [norm_mul, norm_one] at hn
    rw [← sub_eq_add_neg]
    exact hn.symm.trans_le (mul_le_of_le_one_left (norm_nonneg _) (lt_of_not_ge h).le)
  obtain ⟨w, hw, hm⟩ := hs
  have hprod : (z + w) * (z - w) = 1 := by linear_combination -hw
  refine ⟨w, hw, hm, ?_⟩
  rw [joukowski, inv_eq_of_mul_eq_one_right hprod]
  ring

/-- Bernstein bound via the Schläfli–Laplace integral. -/
theorem norm_legendreC_le_root {z w : ℂ} (hw : w ^ 2 = z ^ 2 - 1)
    (hm : 1 ≤ ‖z + w‖) (n : ℕ) : ‖legendreC n z‖ ≤ ‖z + w‖ ^ n := by
  have hprod : (z + w) * (z - w) = 1 := by linear_combination -hw
  have hq : ‖z - w‖ = ‖z + w‖⁻¹ := by
    have hn := congrArg norm hprod
    rw [norm_mul, norm_one] at hn
    exact eq_inv_of_mul_eq_one_right hn
  have hpt : ∀ t : ℝ, ‖(z + w * Real.cos t) ^ n‖ ≤ ‖z + w‖ ^ n := by
    intro t
    rw [norm_pow]
    gcongr
    have he : z + w * Real.cos t = (z + w) * ((1 + Real.cos t) / 2 : ℝ) +
        (z - w) * ((1 - Real.cos t) / 2 : ℝ) := by push_cast; ring
    have h1 : 0 ≤ (1 + Real.cos t) / 2 := by linarith [Real.neg_one_le_cos t]
    have h2 : 0 ≤ (1 - Real.cos t) / 2 := by linarith [Real.cos_le_one t]
    rw [he]
    calc ‖(z + w) * (((1 + Real.cos t) / 2 : ℝ) : ℂ) + (z - w) * (((1 - Real.cos t) / 2 : ℝ) : ℂ)‖
        ≤ ‖z + w‖ * ((1 + Real.cos t) / 2) + ‖z - w‖ * ((1 - Real.cos t) / 2) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ ‖z + w‖ * ((1 + Real.cos t) / 2) + ‖z + w‖ * ((1 - Real.cos t) / 2) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (hq.trans_le ((inv_le_one_of_one_le₀ hm).trans hm)) h2)
      _ = ‖z + w‖ := by ring
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π)
    (f := fun t : ℝ => (z + w * Real.cos t) ^ n) (fun t _ => hpt t)
  rw [legendreC, legP_eq_inv_pi_mul_integral n hw, norm_mul, norm_inv,
    norm_real, Real.norm_of_nonneg Real.pi_pos.le, inv_mul_le_iff₀ Real.pi_pos]
  rwa [sub_zero, abs_of_pos Real.pi_pos, mul_comm _ π] at hb

/-- The bound on the whole filled ellipse, also for the segment r = 1. -/
theorem norm_legendreC_le {z : ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hz : ellipseRadius z ≤ r + r⁻¹) (n : ℕ) : ‖legendreC n z‖ ≤ r ^ n := by
  obtain ⟨w, hw, hm, he⟩ := exists_joukowski_root z
  have hp := ellipseRadius_joukowski (norm_ne_zero_iff.mp (zero_lt_one.trans_le hm).ne')
  rw [he] at hp
  have hle : ‖z + w‖ ≤ r :=
    le_of_not_gt fun h => (ellipse_sum_lt hr h).not_ge (hp.symm.trans_le hz)
  exact (norm_legendreC_le_root hw hm n).trans (pow_le_pow_left₀ (norm_nonneg _) hle n)

end Froissart

/-! ## Heine's expansion on separated ellipses, including the negative real exterior -/

namespace Froissart

open Complex Set Filter
open scoped Real Topology

/-- A uniform prefactor for each exterior. -/
def ellipseCost (R : ℝ) : ℝ := 6 * Real.log (1 + 2 / ((R + R⁻¹) / 2 - 1))

theorem ellipseCost_pos {R : ℝ} (hR : 1 < R) : 0 < ellipseCost R := by
  have h : 0 < (R + R⁻¹) / 2 - 1 := by linarith [ellipse_sum_gt_two hR]
  unfold ellipseCost
  exact mul_pos (by norm_num) (Real.log_pos (lt_add_of_pos_right _ (by positivity)))

/-- Each exterior point lies on some confocal ellipse of at least the prescribed radius. -/
theorem exists_ellipsePath_of_exterior {R : ℝ} (_hR : 1 < R) {z : ℂ}
    (hz : R + R⁻¹ ≤ ellipseRadius z) : ∃ r ≥ R, ∃ t, ellipsePath r t = z := by
  obtain ⟨w, _, hm, he⟩ := exists_joukowski_root z
  have hp := ellipseRadius_joukowski (norm_ne_zero_iff.mp (zero_lt_one.trans_le hm).ne')
  rw [he] at hp
  have hl : R ≤ ‖z + w‖ :=
    le_of_not_gt fun h => (ellipse_sum_lt hm h).not_ge (hz.trans_eq hp)
  refine ⟨‖z + w‖, hl, (z + w).arg, ?_⟩
  rw [ellipsePath, circleMap_zero, norm_mul_exp_arg_mul_I, he]

theorem norm_neumannQ_exterior {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : R + R⁻¹ ≤ ellipseRadius z)
    (n : ℕ) : ‖neumannQ n z‖ ≤ ellipseCost R * R⁻¹ ^ n := by
  obtain ⟨r, hr, θ, rfl⟩ := exists_ellipsePath_of_exterior hR hz
  have hr₀ := zero_lt_one.trans (hR.trans_le hr)
  have hd : 0 < (R + R⁻¹) / 2 - 1 := by linarith [ellipse_sum_gt_two hR]
  have hu : (R + R⁻¹) / 2 - 1 ≤ Real.cosh (Real.log r) - 1 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hr₀]
    linarith [ellipse_sum_le hR.le hr]
  have h := norm_neumannQ_ellipse (Real.log_pos (hR.trans_le hr)) hd hu n θ
  rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hr₀, ← inv_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (zero_lt_one.trans hR) hr) n) (ellipseCost_pos hR).le)

/-- The finite P-Q Christoffel–Darboux identity. The term −1
comes from the inhomogeneous first step of the Q recurrence. -/
theorem neumannQ_christoffel (n : ℕ) {z w : ℂ} (hz : ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ)) :
    (w - z) * (∑ k ∈ Finset.range (n + 1), (2 * k + 1 : ℂ) * legendreC k w * neumannQ k z) =
      (n + 1 : ℂ) * (legendreC (n + 1) w * neumannQ n z -
        legendreC n w * neumannQ (n + 1) z) - 1 := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
      one_mul, legendreC_zero, legendreC_one, neumannQ_one hz]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp := legendreC_recurrence n w
    have hq := neumannQ_recurrence n hz
    push_cast
    rw [show n + 1 + 1 = n + 2 by ring]
    linear_combination -neumannQ (n + 1) z * hp + legendreC (n + 1) w * hq

theorem ellipseRadius_sub_le (z w : ℂ) :
    ellipseRadius z - ellipseRadius w ≤ 2 * ‖z - w‖ := by
  unfold ellipseRadius
  have h1 : ‖z - 1‖ ≤ ‖z - w‖ + ‖w - 1‖ := by
    have := norm_add_le (z - w) (w - 1)
    rwa [sub_add_sub_cancel] at this
  have h2 : ‖z + 1‖ ≤ ‖z - w‖ + ‖w + 1‖ := by
    have := norm_add_le (z - w) (w + 1)
    rwa [show z - w + (w + 1) = z + 1 by ring] at this
  linarith

/-- A certificate for truncation after degree n, also for complex arguments. -/
theorem heine_tail_bound {r R : ℝ} (hr : 1 ≤ r) (hrR : r < R) {z w : ℂ}
    (hz : R + R⁻¹ ≤ ellipseRadius z) (hw : ellipseRadius w ≤ r + r⁻¹) (n : ℕ) :
    ‖(∑ k ∈ Finset.range (n + 1), (2 * k + 1 : ℂ) * legendreC k w * neumannQ k z) -
      (z - w)⁻¹‖ ≤ (n + 1) * (ellipseCost R * (r + 1) / ((R + R⁻¹ - (r + r⁻¹)) / 2)) *
        (r / R) ^ n := by
  have hR : 1 < R := hr.trans_lt hrR
  have hr₀ := zero_lt_one.trans_le hr
  have hR₀ := zero_lt_one.trans hR
  have hK := ellipseCost_pos hR
  have hd : 0 < (R + R⁻¹ - (r + r⁻¹)) / 2 := half_pos (sub_pos.mpr (ellipse_sum_lt hr hrR))
  have hd' : (R + R⁻¹ - (r + r⁻¹)) / 2 ≤ ‖z - w‖ := by linarith [ellipseRadius_sub_le z w]
  have hne := sub_ne_zero.mp (norm_ne_zero_iff.mp (hd.trans_le hd').ne')
  have hz' : ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ) := by
    intro x hx h
    rw [h, ellipseRadius_ofReal hx] at hz
    exact (ellipse_sum_gt_two hR).not_ge hz
  have hC := neumannQ_christoffel n (w := w) hz'
  set D := legendreC (n + 1) w * neumannQ n z - legendreC n w * neumannQ (n + 1) z with hD
  have hne' := sub_ne_zero.mpr hne.symm
  have hexpr : (∑ k ∈ Finset.range (n + 1), (2 * k + 1 : ℂ) * legendreC k w * neumannQ k z) -
      (z - w)⁻¹ = (n + 1 : ℂ) * D / (w - z) := by
    rw [eq_div_iff hne', sub_mul, mul_comm _ (w - z), hC,
      show (z - w)⁻¹ * (w - z) = -1 by
        rw [← neg_sub z w, mul_neg, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]]
    ring
  rw [hexpr, norm_div, norm_mul, norm_sub_rev w z,
    show ‖(n + 1 : ℂ)‖ = n + 1 by exact_mod_cast Complex.norm_natCast (n + 1)]
  have hP1 := norm_legendreC_le hr hw (n + 1)
  have hP0 := norm_legendreC_le hr hw n
  have hQ0 := norm_neumannQ_exterior hR hz n
  have hQ1 := norm_neumannQ_exterior hR hz (n + 1)
  have hDb : ‖D‖ ≤ ellipseCost R * (r / R) ^ n * (r + 1) := by
    have hi := inv_le_one_of_one_le₀ hR.le
    calc
      _ ≤ r ^ (n + 1) * (ellipseCost R * R⁻¹ ^ n) +
          r ^ n * (ellipseCost R * R⁻¹ ^ (n + 1)) := by
        rw [hD]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hP1 hQ0 (norm_nonneg _) (by positivity))
          (mul_le_mul hP0 hQ1 (norm_nonneg _) (by positivity))
      _ = ellipseCost R * (r / R) ^ n * (r + R⁻¹) := by rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (by positivity)
  calc
    _ ≤ (n + 1 : ℝ) * (ellipseCost R * (r / R) ^ n * (r + 1)) /
        ((R + R⁻¹ - (r + r⁻¹)) / 2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hDb (by positivity)) hd hd'
    _ = _ := by ring

private theorem heine_bound_tendsto (C : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Tendsto (fun n : ℕ => (n + 1) * C * ρ ^ n) atTop (𝓝 0) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one h0 h1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
  rw [add_zero] at h
  have := h.const_mul C
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  ring

/-- Uniform Heine series for the entire exterior and a separated, closed inner ellipse. -/
theorem heine_uniform {r R : ℝ} (hr : 1 ≤ r) (hrR : r < R) :
    TendstoUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ => ∑ n ∈ Finset.range N,
      (2 * n + 1 : ℂ) * legendreC n p.1 * neumannQ n p.2) (fun p => (p.2 - p.1)⁻¹) atTop
      {p | ellipseRadius p.1 ≤ r + r⁻¹ ∧ R + R⁻¹ ≤ ellipseRadius p.2} := by
  have hr₀ := zero_lt_one.trans_le hr
  have hR₀ := hr₀.trans hrR
  let C := ellipseCost R * (r + 1) / ((R + R⁻¹ - (r + r⁻¹)) / 2)
  have h := heine_bound_tendsto C (div_nonneg hr₀.le hR₀.le) ((div_lt_one hR₀).mpr hrR)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  refine eventually_atTop.mpr ⟨n₀ + 1, fun N hN p hp => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [dist_comm, dist_eq_norm]
  exact (heine_tail_bound hr hrR hp.2 hp.1 n).trans_lt (hn₀ n (by omega))

end Froissart

/-!
## Legendre series on compact subellipses

A direct contour proof using the Atlas Legendre polynomials and the same
Neumann integral on both sides of the focal segment.
-/

namespace Froissart

open Complex Set MeasureTheory Filter
open scoped Real Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Continuity of the integer-degree kernel away from the closed focal segment. -/
theorem continuousOn_neumannQ (n : ℕ) :
    ContinuousOn (neumannQ n) {z | ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ)} := by
  let U := {z | ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ)}
  let h₀ : (-1 : ℝ) ≤ 1 := by norm_num
  let v := fun t : ℝ => (projIcc (-1) 1 h₀ t : ℝ)
  let F := fun (z : U) (t : ℝ) => (legendre n (v t) : ℂ) / ((z : ℂ) - v t)
  have hv : Continuous v := continuous_subtypeVal.comp continuous_projIcc
  have hF : Continuous (Function.uncurry F) := by
    exact (continuous_ofReal.comp ((continuous_legendre n).comp (hv.comp continuous_snd))).div
      ((continuous_subtypeVal.comp continuous_fst).sub
        (continuous_ofReal.comp (hv.comp continuous_snd)))
      (fun p => sub_ne_zero.mpr (p.1.property (v p.2) (projIcc (-1) 1 h₀ p.2).property))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF (-1) 1
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hi.const_mul (1 / 2 : ℂ)).congr
  intro z
  change (1 / 2 : ℂ) * (∫ t in (-1 : ℝ)..1, F z t) = neumannQ n (z : ℂ)
  rw [neumannQ]
  apply congrArg (fun w : ℂ => 1 / 2 * w)
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le h₀] at hx
  dsimp only [F, v]
  rw [projIcc_of_mem h₀ hx]

/-- Standard Legendre coefficient. The Atlas partial-wave normalization
is related to this by a scalar factor. -/
def analyticLegendreCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1 / 2) * ∫ x : ℝ in (-1)..1, f x * (legendre n x : ℂ)

theorem analyticLegendreCoefficient_eq_contour {f : ℂ → ℂ} {s : ℝ} (hs : 1 < s)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z ≤ s + s⁻¹}) (n : ℕ) :
    analyticLegendreCoefficient f n = (2 * n + 1 : ℂ) / (2 * π * I) *
      ∫ t : ℝ in 0..(2 * π), f (ellipsePath s t) * neumannQ n (ellipsePath s t) *
        deriv (ellipsePath s) t := by
  rw [ellipseProjection hs hf n, analyticLegendreCoefficient]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [I_ne_zero]

/-- The finite Legendre expansion is an integral of the truncated Heine kernel. -/
private theorem analyticLegendrePartialSum_eq_contour {f : ℂ → ℂ} {s : ℝ}
    (hs : 1 < s)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z ≤ s + s⁻¹}) (N : ℕ) (z : ℂ)
    (hW : ContinuousOn (fun t => f (ellipsePath s t) * deriv (ellipsePath s) t)
      (Icc 0 (2 * π))) :
    let W (t : ℝ) := f (ellipsePath s t) * deriv (ellipsePath s) t
    let A (t : ℝ) := ∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) *
      legendreC n z * neumannQ n (ellipsePath s t)
    IntervalIntegrable (fun t => A t * W t) volume 0 (2 * π) ∧
      (∑ n ∈ Finset.range N, analyticLegendreCoefficient f n *
        legendreC n z) =
        (2 * (π : ℂ) * I)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), A t * W t := by
  let T := 2 * π
  let γ := ellipsePath s
  let P := legendreC
  let W (t : ℝ) := f (γ t) * deriv γ t
  let K := Icc (0 : ℝ) T
  let c : ℂ := 2 * π * I
  let Q (n : ℕ) (t : ℝ) := (2 * n + 1 : ℂ) * P n z * neumannQ n (γ t)
  let A (t : ℝ) := ∑ n ∈ Finset.range N, Q n t
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hγc : Continuous γ := continuous_ellipsePath s
  have hγQ (n : ℕ) : ContinuousOn (fun t => neumannQ n (γ t)) K :=
    (continuousOn_neumannQ n).comp hγc.continuousOn fun t _ x hx => ellipsePath_ne_ofReal hs hx t
  have hQ (n : ℕ) : ContinuousOn (fun t => Q n t * W t) K :=
    (continuousOn_const.mul (hγQ n)).mul hW
  have hAint : IntervalIntegrable (fun t => A t * W t) volume 0 T := by
    have hi (n : ℕ) : IntervalIntegrable (fun t => Q n t * W t) volume 0 T :=
      (hQ n).intervalIntegrable_of_Icc hT
    have H := IntervalIntegrable.sum (Finset.range N) (fun n _ => hi n)
    have hsum : (fun t => A t * W t) = ∑ n ∈ Finset.range N, (fun t => Q n t * W t) := by
      funext t
      simp only [A, Finset.sum_mul, Finset.sum_apply]
    rw [hsum]
    exact H
  refine ⟨hAint, ?_⟩
  change (∑ n ∈ Finset.range N, analyticLegendreCoefficient f n * P n z) =
    c⁻¹ * ∫ t in (0 : ℝ)..T, A t * W t
  simp only [A, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => (hQ n).intervalIntegrable_of_Icc hT), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [analyticLegendreCoefficient_eq_contour hs hf n,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp only [Q, W, c, T, γ]
  ring

/-- A uniform error bound for Heine’s kernel bounds the integrated partial sum. -/
private theorem dist_analyticLegendrePartialSum_le {f : ℂ → ℂ} {s : ℝ}
    (hs : 1 < s)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z ≤ s + s⁻¹}) (N : ℕ)
    {z : ℂ} (hz : ellipseRadius z < s + s⁻¹) {δ M : ℝ} (hδ : 0 ≤ δ)
    (hW : ContinuousOn (fun t => f (ellipsePath s t) * deriv (ellipsePath s) t)
      (Icc 0 (2 * π)))
    (hB : ∀ t ∈ Icc 0 (2 * π), ‖f (ellipsePath s t) * deriv (ellipsePath s) t‖ ≤ M)
    (herror : ∀ t ∈ Icc 0 (2 * π), dist
      (∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) *
        legendreC n z * neumannQ n (ellipsePath s t))
      (ellipsePath s t - z)⁻¹ ≤ δ) :
    dist (f z) (∑ n ∈ Finset.range N, analyticLegendreCoefficient f n *
      legendreC n z) ≤
        ‖(2 * (π : ℂ) * I)⁻¹‖ * (δ * M * (2 * π)) := by
  let T := 2 * π
  let γ := ellipsePath s
  let W (t : ℝ) := f (γ t) * deriv γ t
  let K := Icc (0 : ℝ) T
  let c : ℂ := 2 * π * I
  let Q (n : ℕ) (t : ℝ) := (2 * n + 1 : ℂ) *
    legendreC n z * neumannQ n (γ t)
  let A (t : ℝ) := ∑ n ∈ Finset.range N, Q n t
  let L (t : ℝ) := (γ t - z)⁻¹
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hγc : Continuous γ := continuous_ellipsePath s
  obtain ⟨hAint, hAP⟩ := analyticLegendrePartialSum_eq_contour hs hf N z hW
  have hne (t : ℝ) (_ht : t ∈ K) : γ t - z ≠ 0 :=
    sub_ne_zero.mpr (ellipsePath_ne (zero_lt_one.trans hs) hz t)
  have hLint : IntervalIntegrable (fun t => L t * W t) volume 0 T :=
    (((hγc.continuousOn.sub continuousOn_const).inv₀ hne).mul hW).intervalIntegrable_of_Icc hT
  have hLP : f z = c⁻¹ * ∫ t in (0 : ℝ)..T, L t * W t := by
    have H := cauchy_integral_ellipse hs hf hz
    have hI : (∫ t in (0 : ℝ)..T, L t * W t) = c * f z := by
      refine Eq.trans (intervalIntegral.integral_congr (fun t _ => ?_)) H
      dsimp only [L, W, γ]
      ring
    rw [hI, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hE (t : ℝ) (ht : t ∈ K) : ‖(A t - L t) * W t‖ ≤ δ * M := by
    rw [norm_mul]
    exact mul_le_mul (by simpa only [dist_eq_norm] using herror t ht)
      (hB t ht) (norm_nonneg _) hδ
  have hbound : ‖∫ t in (0 : ℝ)..T, (A t - L t) * W t‖ ≤ (δ * M) * T := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := T) (f := fun t => (A t - L t) * W t)
      (fun t ht => hE t (by rw [uIoc_of_le hT] at ht; exact Ioc_subset_Icc_self ht))
    rwa [sub_zero, abs_of_nonneg hT] at H
  rw [dist_comm (f z), dist_eq_norm, hAP, hLP, ← mul_sub,
    ← intervalIntegral.integral_sub hAint hLint, norm_mul]
  change ‖c⁻¹‖ * ‖∫ t in (0 : ℝ)..T, A t * W t - L t * W t‖ ≤ ‖c⁻¹‖ * (δ * M * T)
  simpa only [sub_mul] using mul_le_mul_of_nonneg_left hbound (norm_nonneg (c⁻¹))

/-- Neumann's expansion `f = ∑ aₙ Pₙ` of a function analytic inside the ellipse with foci `±1`
and radius `R > 1` converges uniformly on every closed confocal ellipse of radius `r < R`
(Olver, *Asymptotics and Special Functions*, Chapter 12, Exercise 13.2, p. 473). Olver also
assumes continuity on the closed outer ellipse; analyticity in the open ellipse suffices,
since every ellipse of radius `r < R` lies inside one of radius `r' ∈ (r, R)`. -/
theorem tendstoUniformlyOn_analyticLegendre_expansion {f : ℂ → ℂ} {R r : ℝ}
    (hr : 1 ≤ r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z < R + R⁻¹}) :
    TendstoUniformlyOn (fun N : ℕ => fun z => ∑ n ∈ Finset.range N,
      analyticLegendreCoefficient f n * legendreC n z)
      f atTop {z | ellipseRadius z ≤ r + r⁻¹} := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 1 < s := hr.trans_lt hrs
  let T := 2 * π
  let γ := ellipsePath s
  let P := legendreC
  let W (t : ℝ) := f (γ t) * deriv γ t
  let K := Icc (0 : ℝ) T
  let c : ℂ := 2 * π * I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hT : 0 < T := by dsimp [T]; positivity
  have hγU : MapsTo γ K {z | ellipseRadius z < R + R⁻¹} :=
    fun t _ => (ellipseRadius_ellipsePath (zero_lt_one.trans hs) t).trans_lt
      (ellipse_sum_lt hs.le hsR)
  have hf' : AnalyticOnNhd ℂ f {z | ellipseRadius z ≤ s + s⁻¹} :=
    hf.mono fun _ hz => lt_of_le_of_lt hz (ellipse_sum_lt hs.le hsR)
  have hγc : Continuous γ := continuous_ellipsePath s
  have hW : ContinuousOn W K := (hf.continuousOn.comp hγc.continuousOn hγU).mul
    (continuous_deriv_ellipsePath (zero_lt_one.trans hs).ne').continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hB' (t : ℝ) (ht : t ∈ K) : ‖W t‖ ≤ M := (hB t ht).trans (le_max_left _ _)
  have hH := Metric.tendstoUniformlyOn_iff.mp (heine_uniform hr hrs)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (2 * ‖c⁻¹‖ * M * T)
  have hcn : 0 < ‖c⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hc)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hH δ hδ] with N hN z hz
  have herror (t : ℝ) (_ht : t ∈ K) : dist
      (∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) * P n z * neumannQ n (γ t))
      (γ t - z)⁻¹ ≤ δ := by
    rw [dist_comm]
    exact (hN (z, γ t) ⟨hz, (ellipseRadius_ellipsePath (zero_lt_one.trans hs) t).ge⟩).le
  have H := dist_analyticLegendrePartialSum_le hs hf' N
    (hz.trans_lt (ellipse_sum_lt hr hrs)) hδ.le hW hB' herror
  refine H.trans_lt ?_
  have h0 : ‖c⁻¹‖ * (δ * M * T) = ε / 2 := by
    have hd : δ * (2 * ‖c⁻¹‖ * M * T) = ε :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hd]
  rw [h0]
  linarith

end Froissart

/-!
## Continuation of nonnegative projections

An extension may concern just the absorptive data. A real continuous linear
functional allows real or imaginary projection of a single complex angular
function. This avoids identifying the analytic continuation of an absorptive
part with the imaginary part of an amplitude on a different bank.
-/

namespace Froissart

open Complex Set Filter MeasureTheory
open scoped Real Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

private theorem clm_mul_real (L : ℂ →L[ℝ] ℝ) (z : ℂ) (x : ℝ) :
    L (z * (x : ℂ)) = L z * x := by
  rw [mul_comm z, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

theorem ellipseRadius_ofReal_ge {x : ℝ} (hx : 1 ≤ x) : ellipseRadius (x : ℂ) = 2 * x := by
  rw [ellipseRadius, show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real, norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hx), Real.norm_of_nonneg (by linarith : 0 ≤ x + 1)]
  ring

/-- On the right real part of a subellipse the continued value dominates
the forward value, which in turn dominates the zeroth Legendre coefficient. -/
theorem analyticLegendre_continuation {f : ℂ → ℂ} {r R : ℝ} (hr : 1 ≤ r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z < R + R⁻¹}) (L : ℂ →L[ℝ] ℝ)
    (hpos : ∀ n, 0 ≤ L (analyticLegendreCoefficient f n)) {x : ℝ} (hx : 1 ≤ x)
    (hxr : 2 * x ≤ r + r⁻¹) :
    L (analyticLegendreCoefficient f 0) ≤ L (f 1) ∧ L (f 1) ≤ L (f x) := by
  have ht := tendstoUniformlyOn_analyticLegendre_expansion hr hrR hf
  have h1 : ellipseRadius (1 : ℂ) ≤ r + r⁻¹ := by
    have h0 : ellipseRadius (1 : ℂ) = 2 := by
      simpa only [ofReal_one] using ellipseRadius_ofReal (x := 1) ⟨by norm_num, le_rfl⟩
    have h2 := ellipse_sum_le (show (1 : ℝ) ≤ 1 by norm_num) hr
    simpa only [h0, inv_one, one_add_one_eq_two] using h2
  have h2 := (ellipseRadius_ofReal_ge hx).trans_le hxr
  let c := analyticLegendreCoefficient f
  have hT : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, L (c n)) atTop (𝓝 (L (f 1))) := by
    have h := (L.continuous.tendsto _).comp (ht.tendsto_at (x := (1 : ℂ)) h1)
    have hP (n : ℕ) : legendreC n 1 = 1 := by
      simpa only [ofReal_one, Rate.legendre_at_one] using legendreC_ofReal n 1
    simpa only [Function.comp_def, hP, mul_one, map_sum] using h
  have hT' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, L (c n) * legendre n x)
      atTop (𝓝 (L (f x))) := by
    have h := (L.continuous.tendsto _).comp (ht.tendsto_at (x := (x : ℂ)) h2)
    simpa only [Function.comp_def, legendreC_ofReal, map_sum, clm_mul_real] using h
  refine ⟨ge_of_tendsto hT ?_, le_of_tendsto_of_tendsto' hT hT' ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact Finset.single_le_sum (f := fun n => L (c n)) (fun n _ => hpos n)
      (Finset.mem_range.mpr hN)
  · exact fun N => Finset.sum_le_sum fun n _ => le_mul_of_one_le_right (hpos n)
      (one_le_legendre hx n)

/-- The exact conversion from Atlas partial waves to real projected
Legendre coefficients for any analytic continuation of the physical trace. -/
theorem analyticLegendreCoefficient_trace {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : HasBankValues A B) {s : ℝ} (hs : 4 < s) {f : ℂ → ℂ}
    (hf : ContinuousOn (fun x : ℝ => f x) (Icc (-1) 1)) (L : ℂ →L[ℝ] ℝ)
    (htrace : ∀ x ∈ Icc (-1 : ℝ) 1, L (f x) =
      (upperTrace B s ((s - 4) / 2 * (x - 1))).im) (n : ℕ) :
    L (analyticLegendreCoefficient f n) =
      (2 * (2 * (n : ℝ) + 1) / Real.sqrt ((s - 4) / s)) * (partialWave B n s).im := by
  have hs₀ : 0 < s := by linarith
  have hs₄ := sub_pos.mpr hs
  have hp : 0 < Real.sqrt ((s - 4) / s) := by positivity
  let G := fun x : ℝ => upperTrace B s ((s - 4) / 2 * (x - 1))
  have hG : Continuous G := (continuous_upperTrace h hs.le).comp
    (show Continuous fun x : ℝ => (s - 4) / 2 * (x - 1) by fun_prop)
  have hP := continuous_ofReal.comp (continuous_legendre n)
  have hF : IntervalIntegrable (fun x : ℝ => f x * (legendre n x : ℂ)) volume (-1) 1 :=
    (hf.mul hP.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hG' : IntervalIntegrable (fun x => G x * (legendre n x : ℂ)) volume (-1) 1 :=
    (hG.mul hP).intervalIntegrable _ _
  have he : L (∫ x in (-1 : ℝ)..1, f x * (legendre n x : ℂ)) =
      (∫ x in (-1 : ℝ)..1, G x * (legendre n x : ℂ)).im := by
    have him : (∫ x in (-1 : ℝ)..1, G x * (legendre n x : ℂ)).im =
        ∫ x in (-1 : ℝ)..1, (G x * (legendre n x : ℂ)).im :=
      (intervalIntegral.intervalIntegral_im hG').symm
    rw [← L.intervalIntegral_comp_comm hF, him]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    change L (f x * (legendre n x : ℂ)) = (G x * (legendre n x : ℂ)).im
    simp only [clm_mul_real, htrace x hx, G, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add]
  rw [analyticLegendreCoefficient, show (n : ℂ) + 1 / 2 = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by
    push_cast; rfl, mul_comm, clm_mul_real, he, partialWave_rescale B n hs.le,
    mul_im, ofReal_im, ofReal_re, zero_mul, add_zero]
  dsimp only [G]
  field_simp
  ring

/-- Continue the absorptive data. The scope of analyticity is explicit
so that this theorem applies both to delayed seeds and to higher thresholds. -/
theorem absorptive_continuation {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : HasBankValues A B) {s : ℝ} (hs : 4 < s) {f : ℂ → ℂ}
    {r R : ℝ} (hr : 1 ≤ r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | ellipseRadius z < R + R⁻¹})
    (L : ℂ →L[ℝ] ℝ)
    (htrace : ∀ x ∈ Icc (-1 : ℝ) 1, L (f x) =
      (upperTrace B s ((s - 4) / 2 * (x - 1))).im)
    (hpos : ∀ n, 0 ≤ (partialWave B n s).im) {x : ℝ} (hx : 1 ≤ x) (hxr : 2 * x ≤ r + r⁻¹) :
    2 / Real.sqrt ((s - 4) / s) * (partialWave B 0 s).im ≤ (upperTrace B s 0).im ∧
    (upperTrace B s 0).im ≤ L (f x) := by
  have hf' : ContinuousOn (fun x : ℝ => f x) (Icc (-1) 1) :=
    hf.continuousOn.comp continuous_ofReal.continuousOn fun _ hq =>
      (ellipseRadius_ofReal hq).trans_lt (ellipse_sum_gt_two (hr.trans_lt hrR))
  have hc := analyticLegendreCoefficient_trace h hs hf' L htrace
  have hpositive (n : ℕ) : 0 ≤ L (analyticLegendreCoefficient f n) := by
    rw [hc]
    exact mul_nonneg (by positivity) (hpos n)
  have hv : L (f 1) = (upperTrace B s 0).im := by
    simpa using htrace 1 ⟨by norm_num, le_rfl⟩
  have ht := analyticLegendre_continuation hr hrR hf L hpositive hx hxr
  rw [hc, hv] at ht
  simpa only [Nat.cast_zero, mul_zero, zero_add, mul_one] using ht

theorem ellipse_sum_ellipseScale {s τ : ℝ} (hs : 4 < s) (hτ : 0 ≤ τ) :
    ellipseScale s τ + (ellipseScale s τ)⁻¹ = 2 * (1 + 2 * τ / (s - 4)) := by
  have h := Real.cosh_arcosh (show 1 ≤ 1 + 2 * τ / (s - 4) from
    le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr hs.le)))
  rw [Real.cosh_eq, Real.exp_neg] at h
  unfold ellipseScale
  linarith

/-- Delayed-cut form, stated in physical transfer rather than the angular
coordinate. A continuation of the absorptive data alone suffices. -/
theorem absorptive_transfer {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : HasBankValues A B) {s T : ℝ} (hs : 4 < s)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z | z.re < T ∧ (4 - (s : ℂ) - z).re < T})
    (L : ℂ →L[ℝ] ℝ)
    (htrace : ∀ x ∈ Icc (4 - s) 0, L (f x) = (upperTrace B s x).im)
    (hpos : ∀ n, 0 ≤ (partialWave B n s).im) {t : ℝ} (ht : 0 ≤ t) (ht' : t < T) :
    2 / Real.sqrt ((s - 4) / s) * (partialWave B 0 s).im ≤ (upperTrace B s 0).im ∧
    (upperTrace B s 0).im ≤ L (f t) := by
  obtain ⟨τ, htτ, hτ⟩ := exists_between ht'
  have hs₄ := sub_pos.mpr hs
  have hτ₀ := ht.trans_lt htτ
  have hx : 1 ≤ 1 + 2 * t / (s - 4) := le_add_of_nonneg_right (by positivity)
  have hr : 1 ≤ ellipseScale s t := Real.one_le_exp_iff.mpr (Real.arcosh_nonneg hx)
  have hrR : ellipseScale s t < ellipseScale s τ := by
    by_contra! hge
    have hx' := ellipse_sum_le (one_lt_ellipseScale hs hτ₀).le hge
    rw [ellipse_sum_ellipseScale hs hτ₀.le, ellipse_sum_ellipseScale hs ht] at hx'
    linarith [div_lt_div_of_pos_right (show 2 * t < 2 * τ by linarith) hs₄]
  have hv := (ellipseVertex_ellipseScale hs hτ₀.le).trans_lt hτ
  have hf' : AnalyticOnNhd ℂ (f ∘ transferOfCos s)
      {z | ellipseRadius z < ellipseScale s τ + (ellipseScale s τ)⁻¹} := by
    intro z hz
    have hz' := ellipseVertex_bound hs.le (show ellipseRadius z ≤
      ellipseScale s τ + (ellipseScale s τ)⁻¹ from le_of_lt hz)
    exact (hf _ ⟨hz'.1.trans_lt hv, hz'.2.trans_lt hv⟩).comp
      (show AnalyticAt ℂ (transferOfCos s) z by unfold transferOfCos; fun_prop)
  have htrace' (x : ℝ) (hx' : x ∈ Icc (-1 : ℝ) 1) : L ((f ∘ transferOfCos s) x) =
      (upperTrace B s ((s - 4) / 2 * (x - 1))).im := by
    rw [Function.comp_apply, transferOfCos_real]
    exact htrace _ ⟨by linarith only [mul_le_mul_of_nonneg_left hx'.1 hs₄.le],
      by linarith only [mul_le_mul_of_nonneg_left hx'.2 hs₄.le]⟩
  have hh := absorptive_continuation h hs hr hrR hf' L htrace' hpos hx
    (ellipse_sum_ellipseScale hs ht).ge
  rw [Function.comp_apply, transferOfCos_real, show (s - 4) / 2 * (1 + 2 * t / (s - 4) - 1) = t by
    rw [add_sub_cancel_left]; field_simp] at hh
  exact hh

/-- The original two-variable analyticity and bank hypotheses already imply the
forward floor and continuation on the entire uncut interval 0 ≤ t < 4. -/
theorem upperTrace_im_continuation {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s : ℝ} (hs : 4 < s) (hpos : ∀ n, 0 ≤ (partialWave B n s).im)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 4) :
    2 / Real.sqrt ((s - 4) / s) * (partialWave B 0 s).im ≤ (upperTrace B s 0).im ∧
    (upperTrace B s 0).im ≤ (upperTrace B s t).im := by
  refine absorptive_transfer h hs (f := bankSlice B (fun _ => true) s) ?_ imCLM
    (fun _ _ => rfl) hpos ht ht'
  exact (analyticOnNhd_bankSlice h ha _ hs.le).mono fun _ hz =>
    ⟨fun h₁ => hz.1.not_ge h₁.2, fun h₂ => hz.2.not_ge h₂.2⟩

/-- A consequence for any admissible amplitude. The lower bound uses the
elastic identity below sixteen and the inelastic disk above sixteen. -/
theorem admissible_continuation_floor {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : Admissible A B) {s : ℝ} (hs : 4 < s) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 4) :
    2 / Real.sqrt ((s - 4) / s) * ‖partialWave B 0 s‖ ^ 2 ≤ (upperTrace B s 0).im ∧
    (upperTrace B s 0).im ≤ (upperTrace B s t).im := by
  have hu (n : ℕ) : ‖partialWave B n s‖ ^ 2 ≤ (partialWave B n s).im := by
    rcases le_or_gt s 16 with hle|hgt
    · exact (h.elastic n s hs hle).ge
    · exact (h.inelastic n s hgt).1
  have hh := upperTrace_im_continuation h.boundary h.holomorphic hs
    (fun n => (sq_nonneg _).trans (hu n)) ht ht'
  exact ⟨(mul_le_mul_of_nonneg_left (hu 0) (by positivity)).trans hh.1, hh.2⟩

end Froissart
