module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the exponential over two independent unit intervals

The pushforward by 1 + (x + y) / 2 is supported on [1,2]. Its complex
Laplace integral factors into two ordinary interval integrals. This gives
quadratic decay even when the real part of the frequency has only an
upper bound. The estimate without a denominator also covers zero.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Froissart.SeedAverage

def unitMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance unit_probability : IsProbabilityMeasure unitMeasure :=
  ⟨by simp [unitMeasure]⟩

def parameter (p : ℝ × ℝ) : ℝ := 1 + (p.1 + p.2) / 2

theorem parameter_measurable : Measurable parameter := by
  unfold parameter
  fun_prop

def ν : Measure ℝ := (unitMeasure.prod unitMeasure).map parameter

instance probability : IsProbabilityMeasure ν := by
  unfold ν
  infer_instance

theorem ae_mem : ∀ᵐ a ∂ν, a ∈ Icc (1 : ℝ) 2 := by
  have h : ∀ᵐ x ∂unitMeasure, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  rw [ν, ae_map_iff (p := fun a : ℝ => a ∈ Icc (1:ℝ) 2) parameter_measurable.aemeasurable measurableSet_Icc]
  refine (Measure.ae_prod_iff_ae_ae
    (p := fun p => parameter p ∈ Icc (1 : ℝ) 2)
    (parameter_measurable measurableSet_Icc)).mpr ?_
  filter_upwards [h] with x hx
  filter_upwards [h] with y hy
  change 1 ≤ 1 + (x + y) / 2 ∧ 1 + (x + y) / 2 ≤ 2
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

theorem integrable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc 1 2)) : Integrable f ν := by
  have hi : IntegrableOn f (Icc 1 2) ν := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_mem] at hi

theorem mean_integrable : Integrable (fun a : ℝ => a) ν :=
  integrable_of_continuousOn continuous_id.continuousOn

private theorem unit_mean : (∫ x, x ∂unitMeasure) = (1 : ℝ) / 2 := by
  rw [unitMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

theorem mean : (∫ a, a ∂ν) = (3 : ℝ) / 2 := by
  have hi : Integrable (fun x : ℝ => x) unitMeasure :=
    show IntegrableOn (fun x : ℝ => x) (Icc 0 1) volume from
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have hf := hi.comp_fst unitMeasure
  have hg := hi.comp_snd unitMeasure
  have hsum : Integrable (fun p : ℝ × ℝ => p.1 + p.2) (unitMeasure.prod unitMeasure) := hf.add hg
  rw [ν, integral_map parameter_measurable.aemeasurable (show AEStronglyMeasurable (fun a : ℝ => a) ν from measurable_id.aestronglyMeasurable)]
  change (∫ p : ℝ × ℝ, 1 + (p.1 + p.2) / 2 ∂unitMeasure.prod unitMeasure) = 3 / 2
  rw [integral_add (integrable_const _) (hsum.div_const 2), integral_const,
    integral_div, integral_add hf hg, integral_fun_fst (fun x : ℝ => x),
    integral_fun_snd (fun x : ℝ => x), unit_mean]
  norm_num

variable {C : ℝ} {w : ℂ}

theorem integrable (w : ℂ) : Integrable (fun a : ℝ => Complex.exp ((a : ℂ) * w)) ν :=
  integrable_of_continuousOn (by fun_prop)

private theorem unit_integral (hw : w ≠ 0) :
    (∫ x, Complex.exp (w * (x : ℂ)) ∂unitMeasure) = (Complex.exp w - 1) / w := by
  rw [unitMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hw]
  simp

/-- This factorization is valid at zero before evaluating the one-dimensional integral. -/
theorem factor (w : ℂ) :
    (∫ a, Complex.exp ((a : ℂ) * w) ∂ν) =
      Complex.exp w * (∫ x, Complex.exp (w / 2 * (x : ℂ)) ∂unitMeasure) ^ 2 := by
  let f (x : ℝ) := Complex.exp (w / 2 * (x : ℂ))
  have he (p : ℝ × ℝ) :
      Complex.exp ((parameter p : ℂ) * w) = Complex.exp w * (f p.1 * f p.2) := by
    simp only [f, ← Complex.exp_add]
    apply congrArg Complex.exp
    unfold parameter
    push_cast
    ring
  rw [ν, integral_map parameter_measurable.aemeasurable (integrable w).aestronglyMeasurable]
  simp_rw [he]
  rw [integral_const_mul, integral_prod_mul f f, sq]

theorem integral (hw : w ≠ 0) :
    (∫ a, Complex.exp ((a : ℂ) * w) ∂ν) =
      Complex.exp w * ((Complex.exp (w / 2) - 1) / (w / 2)) ^ 2 := by
  rw [factor, unit_integral (div_ne_zero hw two_ne_zero)]

theorem integral_zero : (∫ a, Complex.exp ((a : ℂ) * 0) ∂ν) = 1 := by
  simp

theorem norm_integral_le (hC : 0 ≤ C) (hwC : w.re ≤ C) :
    ‖∫ a, Complex.exp ((a : ℂ) * w) ∂ν‖ ≤ Real.exp (2 * C) := by
  have hb : ∀ᵐ (a : ℝ) ∂ν, ‖Complex.exp ((a : ℂ) * w)‖ ≤ Real.exp (2 * C) := by
    filter_upwards [ae_mem] with a ha
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact (mul_le_mul_of_nonneg_left hwC (zero_le_one.trans ha.1)).trans
      (mul_le_mul_of_nonneg_right ha.2 hC)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

theorem norm_integral_le_div_sq (hC : 0 ≤ C) (hwC : w.re ≤ C) (hw : w ≠ 0) :
    ‖∫ a, Complex.exp ((a : ℂ) * w) ∂ν‖ ≤ 16 * Real.exp (2 * C) / ‖w‖ ^ 2 := by
  have hb : ‖Complex.exp (w / 2) - 1‖ ≤ 2 * Real.exp (C / 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.div_ofNat_re, norm_one, two_mul]
    exact add_le_add (Real.exp_le_exp.mpr (by linarith only [hwC]))
      (Real.one_le_exp_iff.mpr (by positivity))
  rw [integral hw, norm_mul, Complex.norm_exp, norm_pow, norm_div, norm_div, Complex.norm_two]
  calc
    _ ≤ Real.exp C * (2 * Real.exp (C / 2) / (‖w‖ / 2)) ^ 2 :=
      mul_le_mul (Real.exp_le_exp.mpr hwC)
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb (by positivity)) 2)
        (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [div_div_eq_mul_div, div_pow, mul_pow, mul_pow,
        show Real.exp (C / 2) ^ 2 = Real.exp C by rw [sq, ← Real.exp_add, add_halves],
        show Real.exp (2 * C) = Real.exp C * Real.exp C by rw [two_mul, Real.exp_add]]
      ring

end Froissart.SeedAverage
