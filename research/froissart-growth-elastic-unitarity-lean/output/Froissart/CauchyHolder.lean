module

public import Froissart.CauchyKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scale-independent Cauchy estimate in either open half-plane

Let `d` measure the motion of the pole. When the second pole has height at
least `d`, cancellation permits subtraction of the density at the real part
of the first pole. The resulting integrand is bounded by a multiple of
`d^(μ-1) A((x-re z)/d)`, where `A(u) = |u|^(μ-1)/(1+|u|)` is integrable.
For two arbitrary poles, shift one away from the real line by their distance
and compare both to that point. The same argument controls values in a
complex Banach space, including mixed increments of parameter-dependent rows.
-/

@[expose] public section

noncomputable section

namespace Froissart.Cauchy

open Filter Metric Set MeasureTheory
open scoped Topology Pointwise

/-- The two relevant exponents are `μ-1` near zero and `μ-2` at infinity. -/
def envelope (μ x : ℝ) := |x| ^ (μ - 1) / (1 + |x|)

theorem envelope_nonneg (μ x : ℝ) : 0 ≤ envelope μ x := by
  unfold envelope
  positivity

theorem integrable_envelope {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 1) :
    Integrable (envelope μ) := by
  have hm : Measurable (envelope μ) := by
    unfold envelope
    fun_prop
  have hp : IntegrableOn (envelope μ) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    apply IntegrableOn.union
    · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (show -1 < μ - 1 by linarith)
      refine Integrable.mono' hi hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg _ _), envelope, abs_of_pos hx.1]
      exact div_le_self (Real.rpow_nonneg hx.1.le _) (le_add_of_nonneg_right hx.1.le)
    · have hi := integrableOn_Ioi_rpow_of_lt (show μ - 2 < -1 by linarith) zero_lt_one
      refine Integrable.mono' hi hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h : 0 < x := zero_lt_one.trans hx
      rw [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg _ _), envelope, abs_of_pos h,
        show μ - 2 = μ - 1 - 1 by ring, Real.rpow_sub_one h.ne' (μ - 1)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg h.le _) h
        (le_add_of_nonneg_left zero_le_one)
  have hn : IntegrableOn (envelope μ) (Iio 0) := by
    have hs : -(Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
    have h := hp.comp_neg
    rw [hs] at h
    simpa only [envelope, abs_neg] using! h
  exact integrableOn_univ.mp (by
    rw [← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hn.congr_set_ae Iio_ae_eq_Iic.symm).union hp)

/-- A finite factor for the seminorm, independent of poles, support and target. -/
def factor (μ : ℝ) : ℝ := 16 * ∫ x, envelope μ x

theorem factor_nonneg (μ : ℝ) : 0 ≤ factor μ :=
  mul_nonneg (by norm_num) (integral_nonneg (envelope_nonneg μ))

private theorem scale_envelope {u d : ℝ} (hu : 0 < |u|) (hd : 0 < d) (μ C : ℝ) :
    2 * d * |u|⁻¹ * (4 / (d + |u|)) * (C * |u| ^ μ) =
      (8 * C * d ^ (μ - 1)) * envelope μ (u / d) := by
  unfold envelope
  rw [abs_div, abs_of_pos hd, Real.div_rpow hu.le hd.le,
    Real.rpow_sub_one hu.ne' μ]
  have hp : 0 < d ^ (μ - 1) := by positivity
  have ht : 0 < d + |u| := by positivity
  field_simp
  ring

private theorem scaled_integral {d : ℝ} (hd : 0 < d) (μ C a : ℝ) :
    (∫ x : ℝ, (8 * C * d ^ (μ - 1)) * envelope μ ((x - a) / d)) =
      factor μ / 2 * C * d ^ μ := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ envelope μ (x / d)),
    Measure.integral_comp_div, abs_of_pos hd, smul_eq_mul, Real.rpow_sub_one hd.ne']
  unfold factor
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ C d : ℝ} {f : ℝ → E} {z w : ℂ}

private theorem kernel_bound (hC : 0 ≤ C)
    (hH : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ μ)
    (hzw : 0 < z.im * w.im) (hd : 0 < d)
    (hl : ‖z - w‖ ≤ 2 * d) (hh : d ≤ |w.im|) (x : ℝ) :
    ‖(kernel z x - kernel w x) • (f x - f z.re)‖ ≤
      (8 * C * d ^ (μ - 1)) * envelope μ ((x - z.re) / d) := by
  by_cases hx : x = z.re
  · subst x
    rw [sub_self, smul_zero, norm_zero]
    exact mul_nonneg (by positivity) (envelope_nonneg _ _)
  have hu : 0 < |x - z.re| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have h1 := inv_anti₀ hu (horizontal_le z x)
  have h2 : ‖(x : ℂ) - w‖⁻¹ ≤ 4 / (d + |x - z.re|) := by
    have hw := hh.trans (height_le w x)
    rw [← one_div, div_le_div_iff₀ (hd.trans_le hw) (by positivity)]
    have h := (horizontal_le z x).trans (norm_sub_le_norm_sub_add_norm_sub _ w _)
    rw [norm_sub_rev w z] at h
    linarith only [h, hl, hw]
  have h3 := hH x z.re
  rw [dist_eq_norm, Real.dist_eq] at h3
  rw [norm_smul, kernel_sub (left_ne_zero_of_mul hzw.ne') (right_ne_zero_of_mul hzw.ne'),
    norm_mul, norm_mul, kernel, kernel, norm_inv, norm_inv, ← scale_envelope hu hd μ C]
  exact mul_le_mul (mul_le_mul (mul_le_mul hl h1 (by positivity) (by positivity)) h2
    (by positivity) (by positivity)) h3 (norm_nonneg _) (by positivity)

variable [CompleteSpace E]

theorem transform_local (hμ : 0 < μ) (hμ' : μ < 1) (hC : 0 ≤ C) (hf : Integrable f)
    (hH : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ μ)
    (hzw : 0 < z.im * w.im) (hd : 0 < d)
    (hl : ‖z - w‖ ≤ 2 * d) (hh : d ≤ |w.im|) :
    ‖transform f z - transform f w‖ ≤ factor μ / 2 * C * d ^ μ := by
  rw [transform_sub hf hzw (f z.re), ← scaled_integral hd μ C z.re]
  exact norm_integral_le_of_norm_le
    ((((integrable_envelope hμ hμ').comp_div hd.ne').comp_sub_right z.re).const_mul _)
    (Eventually.of_forall (kernel_bound hC hH hzw hd hl hh))

private theorem bridge (hzw : 0 < z.im * w.im) (hd : 0 < d) (hl : ‖z - w‖ ≤ d) :
    ∃ p : ℂ, 0 < z.im * p.im ∧ 0 < w.im * p.im ∧
      ‖z - p‖ ≤ 2 * d ∧ ‖w - p‖ ≤ 2 * d ∧ d ≤ |p.im| := by
  have h (p : ℂ) (hp : ‖z - p‖ = d) : ‖z - p‖ ≤ 2 * d ∧ ‖w - p‖ ≤ 2 * d := by
    have hw := norm_sub_le_norm_sub_add_norm_sub w z p
    rw [norm_sub_rev w z] at hw
    constructor <;> linarith
  rcases mul_pos_iff.mp hzw with ⟨hz,hw⟩|⟨hz,hw⟩
  · let p := z + (d : ℂ) * Complex.I
    have hp : p.im = z.im + d := by simp [p]
    have ht : 0 < p.im := by linarith
    have he : ‖z - p‖ = d := by simp [p, abs_of_pos hd]
    refine ⟨p, mul_pos hz ht, mul_pos hw ht, (h p he).1, (h p he).2, ?_⟩
    rw [abs_of_pos ht]
    linarith
  · let p := z - (d : ℂ) * Complex.I
    have hp : p.im = z.im - d := by simp [p]
    have ht : p.im < 0 := by linarith
    have he : ‖z - p‖ = d := by simp [p, abs_of_pos hd]
    refine ⟨p, mul_pos_of_neg_of_neg hz ht, mul_pos_of_neg_of_neg hw ht,
      (h p he).1, (h p he).2, ?_⟩
    rw [abs_of_neg ht]
    linarith

/-- Global Hölder control at the same exponent on either open half-plane. -/
theorem transform_holder (hμ : 0 < μ) (hμ' : μ < 1) (hC : 0 ≤ C) (hf : Integrable f)
    (hH : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ μ)
    (hzw : 0 < z.im * w.im) :
    dist (transform f z) (transform f w) ≤ factor μ * C * dist z w ^ μ := by
  rcases eq_or_ne z w with rfl|hne
  · simp [Real.zero_rpow hμ.ne']
  rw [dist_eq_norm, dist_eq_norm]
  have hd := norm_sub_pos_iff.mpr hne
  obtain ⟨p, hp, hp', hl, hl', hh⟩ := bridge hzw hd le_rfl
  have h₁ := transform_local hμ hμ' hC hf hH hp hd hl hh
  have h₂ := transform_local hμ hμ' hC hf hH hp' hd hl' hh
  rw [norm_sub_rev (transform f w)] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (transform f p) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Absolute bound from a comparison at height one. -/
theorem transform_bound (hμ : 0 < μ) (hμ' : μ < 1) (hC : 0 ≤ C) (hf : Integrable f)
    (hH : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ μ) (hz : z.im ≠ 0) :
    ‖transform f z‖ ≤ factor μ / 2 * C + ∫ x, ‖f x‖ := by
  have hz' : 0 < z.im * z.im := mul_self_pos.mpr hz
  obtain ⟨p, hp, -, hl, -, hh⟩ :=
    bridge hz' zero_lt_one (by simp)
  have h₁ := transform_local hμ hμ' hC hf hH hp zero_lt_one hl hh
  rw [Real.one_rpow, mul_one] at h₁
  have h₂ := norm_transform_le_of_dist hf zero_lt_one (fun x _ ↦ hh.trans (height_le p x))
  rw [inv_one, one_mul] at h₂
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)

end Froissart.Cauchy
