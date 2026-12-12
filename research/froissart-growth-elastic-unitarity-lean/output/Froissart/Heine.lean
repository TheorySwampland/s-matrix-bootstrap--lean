/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Heine's integral and the three-term recurrence

Adapted for Atlas 61 from TauCeti e0c9948c, Analysis/SpecialFunctions/Legendre/SecondKind.lean.
Only Heine's definition, convergence, Q₀, Q₁ and the recurrence are retained.
Unused imports and the external hyperbolic inequality have been eliminated.
See vendor/TauCeti.LICENSE.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-- The Legendre function of the second kind `Q_ν(t)`, given by Heine's integral
`∫₀^∞ (t + √(t² - 1) cosh u) ^ (-(ν + 1)) du` with the principal power of the positive base.
It is meaningful for `1 < t` and `-1 < re ν`, where the integral converges absolutely; outside
this range the value carries no meaning. The Gross–Zagier function `Q_{s-1}(t)` is
`legendreQ (s - 1) t`. -/
def legendreQ (ν : ℂ) (t : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1))

/-- Unfolds `Complex.legendreQ` to Heine's integral. -/
theorem legendreQ_def (ν : ℂ) (t : ℝ) :
    legendreQ ν t =
      ∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1)) :=
  (rfl)

/-- At `t = 1` Heine's integrand is the constant `1`, whose integral over `(0, ∞)` diverges, so
`Q_ν(1)` is the junk value `0`. -/
@[simp]
theorem legendreQ_one_right (ν : ℂ) : legendreQ ν 1 = 0 := by
  simp [legendreQ_def, MeasureTheory.measureReal_def]

variable {t : ℝ}

private lemma sqrt_sq_sub_one_pos (ht : 1 < t) : 0 < √(t ^ 2 - 1) :=
  Real.sqrt_pos.2 (by nlinarith)

private lemma sq_sqrt_sq_sub_one (ht : 1 < t) : √(t ^ 2 - 1) ^ 2 = t ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith)

private lemma one_lt_base (ht : 1 < t) (u : ℝ) : 1 < t + √(t ^ 2 - 1) * Real.cosh u := by
  have := mul_nonneg (Real.sqrt_nonneg (t ^ 2 - 1)) (Real.cosh_pos u).le
  linarith

private lemma base_pos (ht : 1 < t) (u : ℝ) : 0 < t + √(t ^ 2 - 1) * Real.cosh u :=
  zero_lt_one.trans (one_lt_base ht u)

/-- The base grows like `e ^ u`: it is at least `√(t² - 1) / 2 · e ^ u`. -/
private lemma mul_exp_le_base (ht : 1 < t) (u : ℝ) :
    √(t ^ 2 - 1) / 2 * Real.exp u ≤ t + √(t ^ 2 - 1) * Real.cosh u := by
  have hb := Real.sqrt_nonneg (t ^ 2 - 1)
  rw [Real.cosh_eq]
  nlinarith [Real.exp_pos (-u)]

private lemma base_rpow_neg_le (ht : 1 < t) {σ : ℝ} (hσ : 0 ≤ σ) (u : ℝ) :
    (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-σ) ≤
      (√(t ^ 2 - 1) / 2) ^ (-σ) * Real.exp (-σ * u) := by
  have hb := sqrt_sq_sub_one_pos ht
  calc (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-σ)
      ≤ (√(t ^ 2 - 1) / 2 * Real.exp u) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (mul_exp_le_base ht u) (by linarith)
    _ = (√(t ^ 2 - 1) / 2) ^ (-σ) * Real.exp (-σ * u) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos u).le, ← Real.exp_mul, mul_comm u]

private lemma integrableOn_base_rpow_neg (ht : 1 < t) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun u => (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-σ)) (Ioi 0) := by
  refine Integrable.mono'
    ((exp_neg_integrableOn_Ioi 0 hσ).const_mul ((√(t ^ 2 - 1) / 2) ^ (-σ))) ?_ ?_
  · exact ((by fun_prop : Continuous fun u => t + √(t ^ 2 - 1) * Real.cosh u).rpow_const
      fun u => Or.inl (base_pos ht u).ne').aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (base_pos ht u).le _)]
    exact base_rpow_neg_le ht hσ.le u

private lemma continuous_cpow_base (ht : 1 < t) (s : ℂ) :
    Continuous fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ s :=
  (continuous_ofReal.comp (by fun_prop)).cpow continuous_const fun u =>
    ofReal_mem_slitPlane.2 (base_pos ht u)

private lemma norm_cpow_base (ht : 1 < t) (s : ℂ) (u : ℝ) :
    ‖((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ s‖ =
      (t + √(t ^ 2 - 1) * Real.cosh u) ^ s.re :=
  norm_cpow_eq_rpow_re_of_pos (base_pos ht u) s

private lemma integrableOn_cpow_neg (ht : 1 < t) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_base_rpow_neg ht hs)
    (continuous_cpow_base ht _).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_cpow_base ht, neg_re]

/-- Heine's integral for `Q_ν(t)` converges absolutely when `-1 < re ν` and `1 < t`. -/
theorem integrableOn_legendreQ_integrand {ν : ℂ} (hν : -1 < ν.re) (ht : 1 < t) :
    IntegrableOn (fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1)))
      (Ioi 0) :=
  integrableOn_cpow_neg ht (by simp; linarith)

/-- An antiderivative of `1 / (t + √(t² - 1) cosh u)`. -/
private lemma hasDerivAt_log_sub_log (ht : 1 < t) (u : ℝ) :
    HasDerivAt (fun u => Real.log (√(t ^ 2 - 1) * Real.exp u + (t - 1)) -
        Real.log (√(t ^ 2 - 1) * Real.exp u + (t + 1)))
      ((t + √(t ^ 2 - 1) * Real.cosh u)⁻¹) u := by
  have hb := sqrt_sq_sub_one_pos ht
  have hb2 := sq_sqrt_sq_sub_one ht
  have h1 : 0 < √(t ^ 2 - 1) * Real.exp u + (t - 1) := by positivity
  have h2 : 0 < √(t ^ 2 - 1) * Real.exp u + (t + 1) := by positivity
  have hd (a : ℝ) : HasDerivAt (fun u => √(t ^ 2 - 1) * Real.exp u + a)
      (√(t ^ 2 - 1) * Real.exp u) u :=
    ((Real.hasDerivAt_exp u).const_mul _).add_const a
  refine ((hd _).log h1.ne').sub ((hd _).log h2.ne') |>.congr_deriv ?_
  have hc := base_pos ht u
  rw [Real.cosh_eq, Real.exp_neg] at hc ⊢
  field_simp
  linear_combination 2 * hb2

/-- `Q₀(t) = ½ log((t + 1) / (t - 1))` for `1 < t`. -/
theorem legendreQ_zero (ht : 1 < t) :
    legendreQ 0 t = (Real.log ((t + 1) / (t - 1)) / 2 : ℝ) := by
  have hb := sqrt_sq_sub_one_pos ht
  have hb2 := sq_sqrt_sq_sub_one ht
  have hint : IntegrableOn (fun u => (t + √(t ^ 2 - 1) * Real.cosh u)⁻¹) (Ioi 0) := by
    simpa [Real.rpow_neg_one] using integrableOn_base_rpow_neg ht one_pos
  have htop : Tendsto (fun u => √(t ^ 2 - 1) * Real.exp u + (t + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.const_mul_atTop hb)
  have hlim : Tendsto (fun u => Real.log (√(t ^ 2 - 1) * Real.exp u + (t - 1)) -
      Real.log (√(t ^ 2 - 1) * Real.exp u + (t + 1))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (htop.const_div_atTop 2))
    rw [Real.log_one] at h
    refine h.congr' (Eventually.of_forall fun u => ?_)
    have h2 : 0 < √(t ^ 2 - 1) * Real.exp u + (t + 1) := by positivity
    have h1 : 0 < √(t ^ 2 - 1) * Real.exp u + (t - 1) := by
      nlinarith [Real.exp_pos u]
    simp only [Function.comp_apply]
    rw [← Real.log_div h1.ne' h2.ne']
    congr 1
    field_simp
    ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => hasDerivAt_log_sub_log ht u) hint hlim
  have hsq : (t + 1) / (t - 1) =
      ((√(t ^ 2 - 1) + (t + 1)) / (√(t ^ 2 - 1) + (t - 1))) ^ 2 := by
    have : 0 < √(t ^ 2 - 1) + (t - 1) := by linarith
    field_simp
    linear_combination 2 * hb2
  have hp : 0 < √(t ^ 2 - 1) + (t - 1) := by linarith
  rw [legendreQ, zero_add]
  simp_rw [cpow_neg_one, ← ofReal_inv]
  rw [integral_complex_ofReal, hval, Real.exp_zero, mul_one, hsq, Real.log_pow,
    Real.log_div (by positivity) hp.ne']
  push_cast
  ring

/-- The derivative of `sinh u · (t + √(t² - 1) cosh u) ^ (-s)`, written in the three powers
`-(s - 1)`, `-s` and `-(s + 1)` of the base. -/
private lemma hasDerivAt_sinh_mul_cpow (ht : 1 < t) (s : ℂ) (u : ℝ) :
    HasDerivAt
      (fun u : ℝ => (Real.sinh u : ℂ) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s))
      ((√(t ^ 2 - 1) : ℂ)⁻¹ *
        ((1 - s) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s - 1)) +
          (2 * s - 1) * t * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s) -
          s * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s + 1)))) u := by
  have hb0 : (√(t ^ 2 - 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_sq_sub_one_pos ht).ne'
  have hb2 : (√(t ^ 2 - 1) : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := by
    exact_mod_cast sq_sqrt_sq_sub_one ht
  have hcs : (Real.cosh u : ℂ) ^ 2 - (Real.sinh u : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq u
  have hC0 : ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (base_pos ht u).ne'
  have hc : HasDerivAt (fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ))
      ((√(t ^ 2 - 1) * Real.sinh u : ℝ) : ℂ) u :=
    (((Real.hasDerivAt_cosh u).const_mul _).const_add t).ofReal_comp
  have hcp := (hasStrictDerivAt_cpow_const (c := -s)
    (ofReal_mem_slitPlane.2 (base_pos ht u))).hasDerivAt.comp u hc
  refine ((Real.hasDerivAt_sinh u).ofReal_comp.mul hcp).congr_deriv ?_
  simp only [Function.comp_apply]
  set C := ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) with hC
  have e1 : C ^ (-s) = C * C ^ (-(s + 1)) := by
    conv_lhs => rw [show -s = 1 + -(s + 1) by ring]
    rw [cpow_add _ _ hC0, cpow_one]
  have e2 : C ^ (-(s - 1)) = C ^ 2 * C ^ (-(s + 1)) := by
    conv_lhs => rw [show -(s - 1) = 2 + -(s + 1) by ring]
    rw [cpow_add _ _ hC0, cpow_two]
  have e3 : C ^ (-s - 1) = C ^ (-(s + 1)) := by
    rw [show -s - 1 = -(s + 1) by ring]
  rw [e1, e2, e3, eq_inv_mul_iff_mul_eq₀ hb0]
  set P := C ^ (-(s + 1))
  simp only [hC, ofReal_add, ofReal_mul]
  linear_combination (P * s * (√(t ^ 2 - 1) : ℂ) ^ 2) * hcs + (P * s) * hb2

/-- Integrating the derivative of `sinh u · (t + √(t² - 1) cosh u) ^ (-s)` over `(0, ∞)`, when
the product tends to `L` at infinity. -/
private lemma integral_sinh_mul_cpow_deriv (ht : 1 < t) {s L : ℂ} (hs : 0 < s.re)
    (h1 : IntegrableOn (fun u : ℝ =>
      (1 - s) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s - 1))) (Ioi 0))
    (hL : Tendsto (fun u : ℝ =>
      (Real.sinh u : ℂ) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) atTop (𝓝 L)) :
    (1 - s) * (∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s - 1))) +
        (2 * s - 1) * t *
          (∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) -
        s * (∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s + 1))) =
      √(t ^ 2 - 1) * L := by
  have hb0 : (√(t ^ 2 - 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_sq_sub_one_pos ht).ne'
  have h2 := (integrableOn_cpow_neg ht hs).const_mul ((2 * s - 1) * t)
  have h3 := (integrableOn_cpow_neg ht (s := s + 1) (by simp; linarith)).const_mul s
  have h12 : IntegrableOn (fun u : ℝ =>
      (1 - s) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s - 1)) +
        (2 * s - 1) * t * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) (Ioi 0) :=
    h1.add h2
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => hasDerivAt_sinh_mul_cpow ht s u) ((h12.sub h3).const_mul _) hL
  rw [integral_const_mul, integral_sub h12 h3, integral_add h1 h2] at hval
  simp only [integral_const_mul, Real.sinh_zero, ofReal_zero, zero_mul, sub_zero] at hval
  rw [← hval]
  field_simp

/-- `Q₁(t) = t Q₀(t) - 1` for `1 < t`. -/
theorem legendreQ_one (ht : 1 < t) : legendreQ 1 t = t * legendreQ 0 t - 1 := by
  have hb := sqrt_sq_sub_one_pos ht
  have hg : ContinuousAt
      (fun y : ℝ => (1 - y ^ 2) / (2 * t * y + √(t ^ 2 - 1) * (1 + y ^ 2))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hb.ne')
  have hreal : Tendsto (fun u => Real.sinh u / (t + √(t ^ 2 - 1) * Real.cosh u)) atTop
      (𝓝 (√(t ^ 2 - 1))⁻¹) := by
    have h := hg.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
    have h0 : (1 - (0 : ℝ) ^ 2) / (2 * t * 0 + √(t ^ 2 - 1) * (1 + 0 ^ 2)) =
        (√(t ^ 2 - 1))⁻¹ := by simp
    rw [h0] at h
    refine h.congr' (Eventually.of_forall fun u => ?_)
    have hc := base_pos ht u
    simp only [Function.comp_apply]
    rw [Real.sinh_eq, Real.exp_neg]
    rw [Real.cosh_eq, Real.exp_neg] at hc ⊢
    field_simp
  have hL : Tendsto (fun u : ℝ =>
      (Real.sinh u : ℂ) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(1 : ℂ))) atTop
      (𝓝 ((√(t ^ 2 - 1))⁻¹ : ℝ)) := by
    refine ((continuous_ofReal.tendsto _).comp hreal).congr fun u => ?_
    rw [Function.comp_apply, cpow_neg_one]
    push_cast
    ring
  have h := integral_sinh_mul_cpow_deriv ht (s := 1) (by simp) (by simp) hL
  have hb' : (√(t ^ 2 - 1) : ℂ) * (((√(t ^ 2 - 1))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [ofReal_inv]
    exact mul_inv_cancel₀ (ofReal_ne_zero.2 hb.ne')
  rw [legendreQ, legendreQ, zero_add]
  linear_combination -h - hb'

/-- The three-term recurrence `(ν + 1) Q_{ν+1}(t) = (2ν + 1) t Q_ν(t) - ν Q_{ν-1}(t)` for
`0 < re ν` and `1 < t`. -/
theorem add_one_mul_legendreQ_add_one {ν : ℂ} (hν : 0 < ν.re) (ht : 1 < t) :
    (ν + 1) * legendreQ (ν + 1) t =
      (2 * ν + 1) * t * legendreQ ν t - ν * legendreQ (ν - 1) t := by
  have hσ : 1 < (ν + 1).re := by simp; linarith
  have hlim : Tendsto (fun u => (√(t ^ 2 - 1) / 2) ^ (-(ν + 1).re) *
      Real.exp (-(((ν + 1).re - 1) * u))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by linarith : 0 < (ν + 1).re - 1))).const_mul
        ((√(t ^ 2 - 1) / 2) ^ (-(ν + 1).re))
  have hL : Tendsto (fun u : ℝ =>
      (Real.sinh u : ℂ) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with u hu
    rw [norm_mul, norm_real, norm_cpow_base ht, neg_re,
      Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 hu)]
    calc Real.sinh u * (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-(ν + 1).re)
        ≤ Real.exp u * ((√(t ^ 2 - 1) / 2) ^ (-(ν + 1).re) *
          Real.exp (-(ν + 1).re * u)) :=
          mul_le_mul (by rw [Real.sinh_eq]; linarith [Real.exp_pos u, Real.exp_pos (-u)])
            (base_rpow_neg_le ht (by linarith) u)
            (Real.rpow_nonneg (base_pos ht u).le _) (Real.exp_pos u).le
      _ = (√(t ^ 2 - 1) / 2) ^ (-(ν + 1).re) * Real.exp (-(((ν + 1).re - 1) * u)) := by
          rw [mul_left_comm, ← Real.exp_add]
          ring_nf
  have h1 := (integrableOn_cpow_neg ht (s := ν + 1 - 1) (by simpa using hν)).const_mul
    (1 - (ν + 1))
  have h := integral_sinh_mul_cpow_deriv ht (s := ν + 1) (by linarith) h1 hL
  rw [legendreQ, legendreQ, legendreQ, show -(ν - 1 + 1) = -(ν + 1 - 1) by ring]
  linear_combination -h

end Complex
