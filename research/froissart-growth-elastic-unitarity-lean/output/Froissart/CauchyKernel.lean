module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy transform and the cancellation in a single half-plane

The complex kernel is `1 / (x - z)`, with no π or i in its normalization.
For two poles on the same side, the difference of kernels is integrable and
has integral zero. The logarithm of the quotient has no branch crossing.
-/

@[expose] public section

noncomputable section

namespace Froissart.Cauchy

open Filter Metric Set MeasureTheory Bornology
open scoped Topology

def kernel (z : ℂ) (x : ℝ) := ((x : ℂ) - z)⁻¹

theorem denom_ne {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ≠ 0 := by
  intro h
  exact hz (by rw [← sub_eq_zero.mp h]; rfl)

theorem height_le (z : ℂ) (x : ℝ) : |z.im| ≤ ‖(x : ℂ) - z‖ := by
  simpa using Complex.abs_im_le_norm ((x : ℂ) - z)

theorem horizontal_le (z : ℂ) (x : ℝ) : |x - z.re| ≤ ‖(x : ℂ) - z‖ :=
  by simpa using Complex.abs_re_le_norm ((x : ℂ) - z)

theorem kernel_measurable (z : ℂ) : Measurable (kernel z) :=
  (Complex.continuous_ofReal.measurable.sub_const z).inv

theorem kernel_sub {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (x : ℝ) :
    kernel z x - kernel w x = (z - w) * kernel z x * kernel w x := by
  unfold kernel
  rw [inv_sub_inv (denom_ne hz x) (denom_ne hw x)]
  field_simp [denom_ne hz x, denom_ne hw x]
  ring

theorem integrable_norm_sq {z : ℂ} (hz : z.im ≠ 0) :
    Integrable fun x ↦ ‖kernel z x‖ ^ 2 := by
  have h := ((integrable_inv_one_add_sq.comp_div hz).comp_sub_right z.re).const_mul
    ((z.im ^ 2)⁻¹)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [kernel]
  rw [norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, ← mul_inv]
  congr 1
  field_simp
  ring

theorem integrable_kernel_sub {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    Integrable fun x ↦ kernel z x - kernel w x := by
  have h := ((integrable_norm_sq hz).add (integrable_norm_sq hw)).const_mul ‖z - w‖
  refine h.mono' ((kernel_measurable z).sub (kernel_measurable w)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [kernel_sub hz hw, norm_mul, norm_mul, mul_assoc, Pi.add_apply]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖kernel z x‖ - ‖kernel w x‖)]) (norm_nonneg _)

private theorem ratio_mem_slit {z w : ℂ} (hzw : 0 < z.im * w.im) (x : ℝ) :
    ((x : ℂ) - z) / ((x : ℂ) - w) ∈ Complex.slitPlane := by
  have hw : w.im ≠ 0 := right_ne_zero_of_mul hzw.ne'
  let q := ((x : ℂ) - z) / ((x : ℂ) - w)
  refine Complex.mem_slitPlane_iff.mpr (or_iff_not_imp_right.mpr ?_)
  intro hn
  have hi : q.im = 0 := not_ne_iff.mp hn
  have hq : q * ((x : ℂ) - w) = (x : ℂ) - z := div_mul_cancel₀ _ (denom_ne hw x)
  have he := congrArg Complex.im hq
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_im, hi, zero_mul, add_zero,
    zero_sub, mul_neg, neg_inj] at he
  change 0 < q.re
  apply pos_of_mul_pos_left _ (sq_nonneg w.im)
  rw [sq, ← mul_assoc, he]
  exact hzw

private theorem log_ratio_deriv {z w : ℂ} (hzw : 0 < z.im * w.im) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.log (((t : ℂ) - z) / ((t : ℂ) - w)))
      (kernel z x - kernel w x) x := by
  have hz : z.im ≠ 0 := left_ne_zero_of_mul hzw.ne'
  have hw : w.im ≠ 0 := right_ne_zero_of_mul hzw.ne'
  have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
  have h := ((hd.sub_const z).div (hd.sub_const w) (denom_ne hw x)).clog_real
    (ratio_mem_slit hzw x)
  convert h using 1
  change kernel z x - kernel w x = (1 * ((x : ℂ) - w) - ((x : ℂ) - z) * 1) /
    ((x : ℂ) - w) ^ 2 / (((x : ℂ) - z) / ((x : ℂ) - w))
  unfold kernel
  field_simp [denom_ne hz x, denom_ne hw x]

private theorem log_ratio_lim {z w : ℂ} (hw : w.im ≠ 0) {l : Filter ℝ}
    (hl : Tendsto (fun x : ℝ ↦ (x : ℂ)) l (cobounded ℂ)) :
    Tendsto (fun t : ℝ ↦ Complex.log (((t : ℂ) - z) / ((t : ℂ) - w))) l (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ (t : ℂ) - w) l (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Function.comp_def, dist_eq_norm] using (tendsto_dist_right_cobounded_atTop w).comp hl
  have hi := (tendsto_inv₀_cobounded.comp hsub).const_mul (w - z)
  have hs : Tendsto (fun t : ℝ ↦ ((t : ℂ) - z) / ((t : ℂ) - w)) l (𝓝 1) := by
    have h := hi.const_add (1 : ℂ)
    rw [mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun t ↦ ?_)
    change 1 + (w - z) * ((t : ℂ) - w)⁻¹ = _
    field_simp [denom_ne hw t]
    ring
  simpa using hs.clog Complex.one_mem_slitPlane

/-- Subtracting a constant density changes no difference of transforms on
one open half-plane. Both poles may approach the real axis arbitrarily. -/
theorem integral_kernel_sub {z w : ℂ} (hzw : 0 < z.im * w.im) :
    (∫ x, kernel z x - kernel w x) = 0 := by
  have hz : z.im ≠ 0 := left_ne_zero_of_mul hzw.ne'
  have hw : w.im ≠ 0 := right_ne_zero_of_mul hzw.ne'
  exact (integral_of_hasDerivAt_of_tendsto (log_ratio_deriv hzw)
    (integrable_kernel_sub hz hw)
    (log_ratio_lim hw (RCLike.tendsto_ofReal_atBot_cobounded ℂ))
    (log_ratio_lim hw (RCLike.tendsto_ofReal_atTop_cobounded ℂ))).trans (sub_self _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Unnormalized Cauchy integral. All identities below supply integrability
wherever the definition is used in the domain of holomorphy. -/
def transform (f : ℝ → E) (z : ℂ) : E := ∫ x, kernel z x • f x

variable {f : ℝ → E} {z w : ℂ}

theorem integrable_of_dist (hf : Integrable f) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x, f x ≠ 0 → r ≤ ‖(x : ℂ) - z‖) :
    Integrable (fun x ↦ kernel z x • f x) := by
  refine (hf.norm.const_mul r⁻¹).mono'
    ((kernel_measurable z).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases h : f x = 0
  · simp [h]
  rw [norm_smul, kernel, norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (hsep x h)) (norm_nonneg _)

theorem integrable_kernel_smul (hf : Integrable f) (hz : z.im ≠ 0) :
    Integrable fun x ↦ kernel z x • f x :=
  integrable_of_dist hf (abs_pos.mpr hz) (fun x _ ↦ height_le z x)

theorem norm_transform_le_of_dist (hf : Integrable f) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x, f x ≠ 0 → r ≤ ‖(x : ℂ) - z‖) :
    ‖transform f z‖ ≤ r⁻¹ * ∫ x, ‖f x‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul r⁻¹) (Eventually.of_forall fun x ↦ ?_)
  by_cases h : f x = 0
  · simp [h]
  rw [norm_smul, kernel, norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (hsep x h)) (norm_nonneg _)

/-- A local positive separation from the nonzero part of the density suffices
for a Bochner-valued complex derivative, including at real regular points. -/
theorem hasDerivAt_transform (hf : Integrable f) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x, f x ≠ 0 → r ≤ ‖(x : ℂ) - z‖) :
    HasDerivAt (transform f) (∫ x, kernel z x ^ 2 • f x) z := by
  have hs : ∀ x, f x ≠ 0 → ∀ u ∈ ball z (r / 2), r / 2 ≤ ‖(x : ℂ) - u‖ := by
    intro x hx u hu
    have h := (hsep x hx).trans (norm_sub_le_norm_sub_add_norm_sub _ u _)
    rw [mem_ball, dist_eq_norm] at hu
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x ↦ kernel u x • f x) (F' := fun u x ↦ kernel u x ^ 2 • f x)
    (bound := fun x ↦ ((r / 2)⁻¹) ^ 2 * ‖f x‖) (ball_mem_nhds z (half_pos hr))
    (Eventually.of_forall fun u ↦
      (kernel_measurable u).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (integrable_of_dist hf hr hsep)
    (((kernel_measurable z).aestronglyMeasurable.pow 2).smul hf.aestronglyMeasurable) ?_
    (hf.norm.const_mul _) ?_).2
  · refine Eventually.of_forall fun x u hu ↦ ?_
    by_cases h : f x = 0
    · simp [h]
    rw [norm_smul, norm_pow, kernel, norm_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (half_pos hr) (hs x h u hu)) _) (norm_nonneg _)
  · refine Eventually.of_forall fun x u hu ↦ ?_
    by_cases h : f x = 0
    · simpa only [h, smul_zero] using (hasDerivAt_const u (0 : E))
    have hn : (x : ℂ) - u ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le (hs x h u hu))
    have hd : HasDerivAt (fun y ↦ kernel y x) (kernel u x ^ 2) u := by
      simpa [kernel, inv_pow, one_div] using! ((hasDerivAt_id' u).const_sub (x : ℂ)).inv hn
    exact hd.smul_const _

theorem differentiableAt_transform (hf : Integrable f)
    (hz : z ∉ ((↑) : ℝ → ℂ) '' tsupport f) (hc : HasCompactSupport f) :
    DifferentiableAt ℂ (transform f) z := by
  have ho := (hc.isCompact.image Complex.continuous_ofReal).isClosed.isOpen_compl
  obtain ⟨r, hr, hsep⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  refine (hasDerivAt_transform hf hr fun x hx ↦ le_of_not_gt fun h ↦ ?_).differentiableAt
  apply hsep (show (x : ℂ) ∈ ball z r by rwa [mem_ball, dist_eq_norm])
  exact ⟨x, subset_tsupport f hx, rfl⟩

theorem transform_sub [CompleteSpace E] (hf : Integrable f) (hzw : 0 < z.im * w.im) (c : E) :
    transform f z - transform f w = ∫ x, (kernel z x - kernel w x) • (f x - c) := by
  have hz := integrable_kernel_smul hf (left_ne_zero_of_mul hzw.ne')
  have hw := integrable_kernel_smul hf (right_ne_zero_of_mul hzw.ne')
  have hq := integrable_kernel_sub (left_ne_zero_of_mul hzw.ne') (right_ne_zero_of_mul hzw.ne')
  have h : Integrable fun x ↦ (kernel z x - kernel w x) • f x := by
    simpa only [sub_smul] using! hz.sub hw
  simp_rw [smul_sub]
  rw [integral_sub h (hq.smul_const c), integral_smul_const, integral_kernel_sub hzw,
      zero_smul, sub_zero]
  simp_rw [sub_smul]
  exact (integral_sub hz hw).symm

end Froissart.Cauchy
