module

public import Froissart.BoundaryWave
public import Froissart.Projection
public import Froissart.Resolvent
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

section

/-!
# Symmetric subtractions on a closed half-plane

No principal values and no bounds for the normal derivative at a cut are
needed. The three difference quotients at x, -x, and 0 are continuous across
the physical segment. Reflection of the real integration variable removes
the constant rational counterterm by an elementary Poisson integral.
-/

open Complex Set MeasureTheory Filter
open scoped Topology Interval

namespace Froissart.Dispersion

def upper : Set ℂ := {z | 0 ≤ z.im}

def interiorUpper : Set ℂ := {z | 0 < z.im}

def Vanishes (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z ∈ upper, R ≤ ‖z‖ → ‖z‖ * ‖f z‖ ≤ ε

variable {f : ℂ → ℂ} {x y R a p C : ℝ}

theorem real_continuous (h : ContinuousOn f upper) : Continuous (fun t : ℝ => f t) :=
  h.comp_continuous Complex.continuous_ofReal (fun t => by simp [upper])

private theorem rect_identity (hc : ContinuousOn f upper) (hd : DifferentiableOn ℂ f interiorUpper)
    (hR : 0 ≤ R) :
    (∫ x : ℝ in -R..R, f x) = (∫ x : ℝ in -R..R, f (x + R * I)) -
      I * (∫ y : ℝ in 0..R, f (R + y * I)) + I * (∫ y : ℝ in 0..R, f (↑(-R) + y * I)) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    ⟨-R,0⟩ ⟨R,R⟩
  simp only [uIcc_of_le hR, min_eq_left hR, max_eq_right hR, ofReal_zero, zero_mul,
    add_zero, smul_eq_mul] at h
  have h₀ := h (hc.mono (fun _ hz => hz.2.1)) (hd.mono (fun _ hz => hz.2.1))
  linear_combination h₀

/-- Closing a symmetric interval by three big edges. -/
theorem rectangle (hc : ContinuousOn f upper) (hd : DifferentiableOn ℂ f interiorUpper)
    (hv : Vanishes f) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, f x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, hv (ε/8) (by positivity)] with R hR hb
  have hle (z : ℂ) (hz : 0 ≤ z.im) (hr : R ≤ ‖z‖) : ‖f z‖ ≤ ε/8/R := by
    rw [le_div_iff₀ hR, mul_comm]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (hb z hz hr)
  have ht : ‖∫ t : ℝ in -R..R, f (t + R * I)‖ ≤ ε/4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε/8/R) (fun t _ => hle _ ?_ ?_)).trans_eq ?_
    · simpa using hR.le
    · simpa using im_le_norm ((t:ℂ) + R * I)
    · rw [abs_of_nonneg (show 0 ≤ R - -R by linarith)]
      field_simp
      ring
  have hs (u : ℝ) (hu : |u| = R) : ‖I * ∫ t : ℝ in 0..R, f (u + t * I)‖ ≤ ε/8 := by
    rw [norm_mul, norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε/8/R) (fun t ht => hle _ ?_ ?_)).trans_eq ?_
    · rw [uIoc_of_le hR.le] at ht
      simpa using ht.1.le
    · simpa [hu] using abs_re_le_norm ((u:ℂ) + t * I)
    · rw [sub_zero, abs_of_pos hR]
      field_simp
  rw [dist_zero_right, rect_identity hc hd hR.le]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have h₁ := hs R (abs_of_pos hR)
  have h₂ := hs (-R) (by rw [abs_neg, abs_of_pos hR])
  exact lt_of_le_of_lt (add_le_add ((norm_sub_le _ _).trans (add_le_add ht h₁)) h₂) (by linarith)

/-- Three removable slopes and one pole strictly below the integration contour. -/
def subtracted (f : ℂ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  (dslope f (x:ℂ) z + dslope f (-(x:ℂ)) z) / 2 - dslope f 0 z -
    (f 0 - f x) / (z + I)

theorem add_I_ne {z : ℂ} (h : z ∈ upper) : z + I ≠ 0 := by
  intro hz
  have hi := congrArg Complex.im hz
  simp at hi
  change 0 ≤ z.im at h
  linarith

theorem continuousOn_subtracted (hc : ContinuousOn f upper)
    (hd : ∀ t ∈ Icc (-1:ℝ) 1, DifferentiableAt ℂ f (t:ℂ)) (hx : x ∈ Icc (-1:ℝ) 1) :
    ContinuousOn (subtracted f x) upper := by
  have h (z : ℂ) (h : DifferentiableAt ℂ f z) : ContinuousOn (dslope f z) upper := by
    intro w hw
    by_cases he : w = z
    · subst w
      exact (continuousAt_dslope_same.mpr h).continuousWithinAt
    exact (continuousWithinAt_dslope_of_ne he).mpr (hc _ hw)
  have hn := hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hz := hd 0 (by norm_num)
  rw [ofReal_neg] at hn
  rw [ofReal_zero] at hz
  exact ((((h _ (hd x hx)).add (h _ hn)).div_const _).sub (h _ hz)).sub
    (continuousOn_const.div (continuousOn_id.add continuousOn_const) (fun _ hy => add_I_ne hy))

set_option maxHeartbeats 480000 in
theorem differentiableOn_subtracted (hd : DifferentiableOn ℂ f interiorUpper) (x : ℝ) :
    DifferentiableOn ℂ (subtracted f x) interiorUpper := by
  have h (z : ℂ) (hz : z.im = 0) : DifferentiableOn ℂ (dslope f z) interiorUpper :=
    (differentiableOn_dslope_of_notMem (by simp [interiorUpper,hz] : z ∉ interiorUpper)).mpr hd
  have hnum : DifferentiableOn ℂ (fun _ : ℂ => f 0 - f x) interiorUpper :=
    differentiableOn_const _
  have hden : DifferentiableOn ℂ (fun z : ℂ => z + I) interiorUpper :=
    differentiableOn_id.add (differentiableOn_const _)
  have hdiv := hnum.div hden (fun z hz => add_I_ne (z := z) ((show 0 < z.im from hz).le))
  have hu := ((h (x:ℂ) rfl).add (h (-↑x) (by simp))).div_const (2:ℂ)
  exact (hu.sub (h 0 rfl)).sub hdiv


/-- This equality isolates the two decay orders at infinity. -/
theorem subtracted_far (he : f (-(x:ℂ)) = f x) {z : ℂ}
    (hz : z ≠ 0) (hx : z - (x:ℂ) ≠ 0) (hn : z + (x:ℂ) ≠ 0) (hi : z + I ≠ 0) :
    subtracted f x z =
      (x:ℂ)^2 * (f z - f x) / (z * (z - x) * (z + x)) +
        (f 0 - f x) * I / (z * (z + I)) := by
  have hnx : z ≠ -(x:ℂ) := sub_ne_zero.mp (by simpa using hn)
  rw [subtracted, dslope_of_ne _ (sub_ne_zero.mp hx), dslope_of_ne _ hnx,
    dslope_of_ne _ hz, slope_def_field, slope_def_field, slope_def_field, sub_zero,
    sub_neg_eq_add, he]
  field_simp
  ring

theorem large_ne {z w : ℂ} (hz : 2 ≤ ‖z‖) (hw : ‖w‖ ≤ 1) :
    0 < ‖z‖/2 ∧ ‖z‖/2 ≤ ‖z - w‖ ∧ ‖z‖/2 ≤ ‖z + w‖ := by
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [norm_sub_norm_le z w]
  · have h := norm_sub_norm_le z (-w)
    rw [norm_neg, sub_neg_eq_add] at h
    linarith

/-- A power bound strictly below two suffices, without a rate at any cut. -/
theorem vanishes_subtracted (he : f (-(x:ℂ)) = f x) (hx : x ∈ Icc (-1:ℝ) 1)
    (hp : 0 ≤ p) (hp' : p < 2) (hC : 0 ≤ C)
    (hf : ∀ z ∈ upper, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ p) :
    Vanishes (subtracted f x) := by
  have hx' : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hl : Tendsto (fun t : ℝ =>
      4 * (C + ‖f x‖) * t ^ (p-2) + 2 * ‖f 0 - f x‖ / t) atTop (𝓝 0) := by
    have ht := tendsto_rpow_neg_atTop (by linarith : 0 < 2-p)
    rw [neg_sub] at ht
    simpa using (ht.const_mul (4 * (C + ‖f x‖))).add
      (tendsto_id.const_div_atTop (2 * ‖f 0 - f x‖))
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually (Iic_mem_nhds hε))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℝ)] with R hR hR' z hz h
  have hz' : 2 ≤ ‖z‖ := hR'.trans h
  have h₁ : 1 ≤ ‖z‖ := by linarith
  have h₀ : 0 < ‖z‖ := by linarith
  obtain ⟨hd,hm,ha⟩ := large_ne hz' hx'
  have hi := (large_ne hz' (norm_I.le)).2.2
  have hb : ‖f z - f x‖ ≤ (C + ‖f x‖) * ‖z‖ ^ p := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf z hz h₁)
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow h₁ hp)))
  rw [subtracted_far he (norm_pos_iff.mp h₀) (norm_pos_iff.mp (hd.trans_le hm))
    (norm_pos_iff.mp (hd.trans_le ha)) (add_I_ne hz)]
  refine le_trans ?_ (hN ‖z‖ (hR.trans h))
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀.le).trans ?_
  rw [mul_add, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
    norm_I, mul_one]
  apply add_le_add
  · calc
      _ ≤ ‖z‖ * (1^2 * ((C + ‖f x‖) * ‖z‖ ^ p) / (‖z‖ * (‖z‖/2) * (‖z‖/2))) := by
        gcongr
      _ = _ := by
        rw [Real.rpow_sub h₀, Real.rpow_two]
        field_simp
        ring
  · calc
      _ ≤ ‖z‖ * (‖f 0 - f x‖ / (‖z‖ * (‖z‖/2))) := by gcongr
      _ = _ := by field_simp

end Froissart.Dispersion

namespace Froissart.Dispersion

variable {f : ℂ → ℂ} {x t a p C : ℝ}

/-- Positive on the cut up to the harmless vanishing at x = 0. -/
def kernel (t x : ℝ) : ℝ := x^2 / (t * (t - x) * (t + x))

def jump (f : ℂ → ℂ) (t : ℝ) : ℂ := f t - f (-(t:ℂ))

def density (f : ℂ → ℂ) (x t : ℝ) : ℂ := (kernel t x : ℂ) * jump f t

theorem fold_subtracted (he : f (-(x:ℂ)) = f x)
    (ht : t ≠ 0) (h₁ : t ≠ x) (h₂ : t ≠ -x) :
    subtracted f x t + subtracted f x (-(t:ℂ)) = density f x t +
      (↑((1+t^2)⁻¹ : ℝ) : ℂ) * (2 * I * (f 0 - f x)) := by
  have h : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have hp : (t:ℂ) - x ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne h₁)
  have hm : (t:ℂ) + x ≠ 0 := by
    simpa using sub_ne_zero.mpr (ofReal_injective.ne h₂)
  have hn : -(t:ℂ) - x ≠ 0 := by
    rw [show -(t:ℂ) - x = -((t:ℂ) + x) by ring]
    exact neg_ne_zero.mpr hm
  have hh : -(t:ℂ) + x ≠ 0 := by rw [neg_add_eq_sub]; exact sub_ne_zero.mpr (ofReal_injective.ne h₁.symm)
  have hi : (t:ℂ) + I ≠ 0 := add_I_ne (by simp [upper])
  have hj : -(t:ℂ) + I ≠ 0 := add_I_ne (by simp [upper])
  have hI : 1 + (t:ℂ)^2 = -((t:ℂ) + I) * (-(t:ℂ) + I) := by
    linear_combination Complex.I_sq
  rw [subtracted_far he h hp hm hi, subtracted_far he (neg_ne_zero.mpr h) hn hh hj,
    density, kernel, jump]
  push_cast
  rw [hI]
  field_simp
  ring

theorem fold_integral {g : ℂ → ℂ} (hg : ContinuousOn g upper) (R : ℝ) :
    (∫ t : ℝ in -R..R, g t) = ∫ t : ℝ in 0..R, (g t + g (-(t:ℂ))) := by
  have h := real_continuous hg
  have hn : Continuous (fun t : ℝ => g (-(t:ℂ))) := by
    simpa only [Function.comp_def, ofReal_neg] using h.comp continuous_neg
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _) (hn.intervalIntegrable _ _)]
  have hs := intervalIntegral.integral_comp_neg (fun t : ℝ => g t) (a := 0) (b := R)
  simp only [neg_zero, ofReal_neg] at hs
  rw [hs, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]

private theorem ae_ne (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by
  rw [ae_iff]
  simp

/-- A symmetric subtracted dispersion formula, requiring only the integrability
of the folded density. The singular real points in the slopes are removable. -/
theorem representation (hc : ContinuousOn f upper) (hf : DifferentiableOn ℂ f interiorUpper)
    (hd : ∀ t ∈ Icc (-1:ℝ) 1, DifferentiableAt ℂ f (t:ℂ)) (hx : x ∈ Icc (-1:ℝ) 1)
    (ha : 1 < a) (he : ∀ t : ℝ, |t| ≤ a → f (-(t:ℂ)) = f t)
    (hv : Vanishes (subtracted f x)) (hi : IntegrableOn (density f x) (Ioi a)) :
    (∫ t in Ioi a, density f x t) = (Real.pi:ℂ) * I * (f x - f 0) := by
  let g := subtracted f x
  let H := (Ioi a).indicator (density f x)
  let Z := 2 * I * (f 0 - f x)
  let P := fun t : ℝ => (↑((1+t^2)⁻¹ : ℝ) : ℂ) * Z
  have hgc : ContinuousOn g upper := continuousOn_subtracted hc hd hx
  have hrect := rectangle hgc (differentiableOn_subtracted hf x) hv
  have hH : Integrable H := hi.integrable_indicator measurableSet_Ioi
  have hP : Integrable P := (integrable_inv_one_add_sq.ofReal (𝕜 := ℂ)).mul_const Z
  have hl := intervalIntegral_tendsto_integral_Ioi 0
    (hH.add hP).integrableOn (tendsto_id (x := (atTop : Filter ℝ)))
  have h₀ : (∫ t in Ioi 0, H t + P t) = 0 := by
    refine tendsto_nhds_unique hl (hrect.congr' ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    rw [fold_integral hgc]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne 0, ae_ne x, ae_ne (-x)] with t ht h₁ h₂ ht'
    rw [uIoc_of_le hR] at ht'
    rw [show g = subtracted f x from rfl,
      fold_subtracted (he x ((abs_le.mpr hx).trans ha.le)) ht h₁ h₂]
    change _ = H t + P t
    by_cases hta : t ∈ Ioi a
    · rw [show H t = density f x t from Set.indicator_of_mem hta _]
    have ht₀ := ht'.1.le
    have ht₁ : |t| ≤ a := by rw [abs_of_nonneg ht₀]; exact le_of_not_gt hta
    have hh : H t = 0 := Set.indicator_of_notMem hta _
    simp only [density,jump,he t ht₁,sub_self,mul_zero,hh,P,Z]
  rw [integral_add hH.integrableOn hP.integrableOn] at h₀
  have hHa : (∫ t in Ioi 0, H t) = ∫ t in Ioi a, density f x t := by
    unfold H
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (by linarith : 0 ≤ a))]
  have hPa : (∫ t in Ioi 0, P t) = ((Real.pi:ℂ)/2) * Z := by
    unfold P
    rw [integral_mul_const, integral_complex_ofReal, integral_Ioi_inv_one_add_sq]
    simp
  rw [hHa,hPa] at h₀
  unfold Z at h₀
  linear_combination h₀

end Froissart.Dispersion

end

section

/-!
# Projection of the folded dispersion integral

The multiplying kernel is real. Its absolute majorant on the two-dimensional
integration domain is a constant times t^(p-3), even for degree two.
-/

open Set Real MeasureTheory Filter
open scoped Topology Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Dispersion

variable {f : ℂ → ℂ} {x t a p C : ℝ} {n : ℕ}

/-- Angular cut starting at a > 1. The derivative assumption concerns only
the entire physical segment inside the gap, never the outer edges of the cut. -/
structure Slice (f : ℂ → ℂ) (a p C : ℝ) : Prop where
  cut : 1 < a
  closed : ContinuousOn f upper
  holomorphic : DifferentiableOn ℂ f interiorUpper
  segment : ∀ t ∈ Icc (-1:ℝ) 1, DifferentiableAt ℂ f (t:ℂ)
  symmetric : ∀ t : ℝ, |t| ≤ a → f (-(t:ℂ)) = f t
  nonneg : 0 ≤ C
  power : 0 ≤ p
  small : p < 2
  bound : ∀ z ∈ upper, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ p

def majorant (a C p t : ℝ) := (2*C / ((a-1)/a)^2) * t ^ (p-3)

theorem Slice.jump_bound (h : Slice f a p C) (ht : a < t) : ‖jump f t‖ ≤ 2*C*t^p := by
  have ht₁ := h.cut.trans ht
  have ht₀ := zero_lt_one.trans ht₁
  have h₁ := h.bound (t:ℂ) (by simp [upper])
    (by rw [Complex.norm_real, Real.norm_of_nonneg ht₀.le]; exact ht₁.le)
  have h₂ := h.bound (-(t:ℂ)) (by simp [upper])
    (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht₀.le]; exact ht₁.le)
  simp only [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht₀.le] at h₁ h₂
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem kernel_bound (ha : 1 < a) (ht : a < t) (hx : x ∈ Icc (-1:ℝ) 1) :
    |kernel t x| ≤ 1 / (t * ((a-1)/a*t) * ((a-1)/a*t)) := by
  have ha₀ := zero_lt_one.trans ha
  have ht₀ := ha₀.trans ht
  have hd := sub_pos.mpr ha
  have h₁ : (a-1)/a*t ≤ t-1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha₀]
    linarith
  have h₂ : (a-1)/a*t ≤ t-x := by linarith [hx.2]
  have h₃ : (a-1)/a*t ≤ t+x := by linarith [hx.1]
  have hp : 0 < (a-1)/a*t := by positivity
  have hz : 0 < t-x := hp.trans_le h₂
  have hw : 0 < t+x := hp.trans_le h₃
  have hxx : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  rw [kernel, abs_of_nonneg (by positivity)]
  gcongr

theorem Slice.density_bound (h : Slice f a p C) (ht : a < t) (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖density f x t‖ ≤ majorant a C p t := by
  have ha := h.cut
  have ha₀ := zero_lt_one.trans ha
  have ht₀ := ha₀.trans ht
  have hd := sub_pos.mpr ha
  rw [density, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (kernel_bound ha ht hx) (h.jump_bound ht) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [majorant, Real.rpow_sub ht₀, Real.rpow_ofNat]
  field_simp

theorem Slice.majorant_integrable (h : Slice f a p C) : IntegrableOn (majorant a C p) (Ioi a) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith [h.small] : p-3 < -1)
    (zero_lt_one.trans h.cut)).const_mul _

theorem Slice.jump_continuous (h : Slice f a p C) : Continuous (jump f) := by
  have ht := real_continuous h.closed
  have hn : Continuous (fun t : ℝ => f (-(t:ℂ))) := by
    simpa only [Function.comp_def, Complex.ofReal_neg] using ht.comp continuous_neg
  exact ht.sub hn

theorem Slice.integrable (h : Slice f a p C) (hx : x ∈ Icc (-1:ℝ) 1) :
    IntegrableOn (density f x) (Ioi a) := by
  have hm : Measurable (density f x) := by
    have hj := h.jump_continuous.measurable
    unfold density kernel
    fun_prop
  refine Integrable.mono' h.majorant_integrable hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact h.density_bound ht hx

theorem Slice.dispersion (h : Slice f a p C) (hx : x ∈ Icc (-1:ℝ) 1) :
    (∫ t in Ioi a, density f x t) = (π:ℂ) * Complex.I * (f x - f 0) :=
  representation h.closed h.holomorphic h.segment hx h.cut h.symmetric
    (vanishes_subtracted (h.symmetric _ ((abs_le.mpr hx).trans h.cut.le)) hx
      h.power h.small h.nonneg h.bound) (h.integrable hx)

theorem Slice.exchange (h : Slice f a p C) (n : ℕ) :
    (∫ x in (-1:ℝ)..1, (∫ t in Ioi a, density f x t) * (legendre n x : ℂ)) =
      ∫ t in Ioi a, ∫ x in (-1:ℝ)..1, density f x t * (legendre n x : ℂ) := by
  let F (x t : ℝ) := density f x t * (legendre n x : ℂ)
  have hm : Measurable (Function.uncurry F) := by
    have hj := h.jump_continuous.measurable
    have hl := (continuous_legendre n).measurable
    unfold Function.uncurry F density kernel
    fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume.restrict (Ioi a))) := by
    have hi₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (-1:ℝ) 1) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hi₂ : Integrable (majorant a C p) (volume.restrict (Ioi a)) := h.majorant_integrable
    refine Integrable.mono' (hi₁.mul_prod hi₂) hm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with z hz
    have hx := Ioc_subset_Icc_self hz.1
    change ‖density f z.1 z.2 * (legendre n z.1 : ℂ)‖ ≤ 1 * majorant a C p z.2
    rw [one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_le_one n hx)).trans
      (h.density_bound hz.2 hx)
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← integral_mul_const]
  exact integral_integral_swap hi

theorem integral_legendre_zero (hn : 0 < n) :
    (∫ x in (-1:ℝ)..1, legendre n x) = 0 := by
  have h := integral_mul_legendre_zero (1 : Polynomial ℝ) (n := n)
    (by rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr hn)
  simpa only [Polynomial.eval_one, one_mul] using h

theorem kernel_projection (ht : 1 < t) (hn : Even n) (hn' : 0 < n) :
    (∫ x in (-1:ℝ)..1, kernel t x * legendre n x) = 2 * qLeg n t := by
  let g (x : ℝ) := legendre n x / (t-x)
  have hg : ContinuousOn g (Icc (-1:ℝ) 1) :=
    (continuous_legendre n).continuousOn.div (continuous_const.sub continuous_id').continuousOn
      (fun _ hx => (sub_pos.mpr (lt_of_le_of_lt hx.2 ht)).ne')
  have h₁ : IntervalIntegrable g volume (-1) 1 :=
    hg.intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable (fun x => g (-x)) volume (-1) 1 :=
    (hg.comp (continuous_neg.continuousOn) fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩).intervalIntegrable_of_Icc (by norm_num)
  have h₃ := (continuous_legendre n).intervalIntegrable (μ := volume) (-1) 1
  have he : (∫ x in (-1:ℝ)..1, kernel t x * legendre n x) =
      ∫ x in (-1:ℝ)..1, (g x + g (-x)) / 2 - legendre n x / t := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    have htx : 0 < t-x := by linarith [hx.2]
    have htx' : 0 < t+x := by linarith [hx.1]
    have ht' := zero_lt_one.trans ht
    dsimp only [g,kernel]
    rw [legendre_neg, hn.neg_one_pow, one_mul, sub_neg_eq_add]
    field_simp
    ring
  have href := intervalIntegral.integral_comp_neg g (a := -1) (b := 1)
  simp only [neg_neg] at href
  rw [he, intervalIntegral.integral_sub ((h₁.add h₂).div_const _) (h₃.div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_add h₁ h₂, integral_legendre_zero hn', href, qLeg_eq_integral n ht]
  dsimp only [g]
  ring

theorem Slice.project (h : Slice f a p C) (hn : Even n) (hn' : 0 < n) :
    (π:ℂ) * Complex.I * (∫ x in (-1:ℝ)..1, f x * (legendre n x : ℂ)) =
      ∫ t in Ioi a, (2 * (qLeg n t : ℂ)) * jump f t := by
  have hc := real_continuous h.closed
  have hl := Complex.continuous_ofReal.comp (continuous_legendre n)
  have hz : (∫ x in (-1:ℝ)..1, (legendre n x : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_legendre_zero hn', Complex.ofReal_zero]
  have hsub : (∫ x in (-1:ℝ)..1, (f x - f 0) * (legendre n x : ℂ)) =
      ∫ x in (-1:ℝ)..1, f x * (legendre n x : ℂ) := by
    simp_rw [sub_mul]
    have hi : IntervalIntegrable (fun x : ℝ => f x * (legendre n x : ℂ)) volume (-1) 1 :=
      (hc.mul hl).intervalIntegrable _ _
    have hi' : IntervalIntegrable (fun x : ℝ => f 0 * (legendre n x : ℂ)) volume (-1) 1 :=
      (continuous_const.mul hl).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi hi', intervalIntegral.integral_const_mul,
      hz, mul_zero, sub_zero]
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ ((h.exchange n).trans ?_)
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    rw [h.dispersion hx, ← mul_assoc _ (f (x:ℂ) - f 0)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← show (↑(2 * qLeg n t) : ℂ) = 2 * (qLeg n t : ℂ) by push_cast; rfl,
      ← kernel_projection (h.cut.trans ht) hn hn', ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [density, Complex.ofReal_mul]
    ring

end Froissart.Dispersion

end

section

/-!
# Froissart–Gribov inversion of the original joint boundary values

The angular upper half-plane has signs (+,+,-). Reflection interchanges the
last two entries. At the right cut the u entry is immaterial, and in the gap
the two transfer entries are both immaterial, including either threshold.
-/

open Complex Set MeasureTheory
open scoped Real Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {p s t : ℝ} {n : ℕ} {A : Point → ℂ} {B : Trace}

/-- A fixed upper angular chart, on and above the real axis. -/
def angular (B : Trace) (s : ℝ) : ℂ → ℂ :=
  bankSlice B (bankSigns true true false) s ∘ transferOfCos s

theorem transferOfCos_im (s : ℝ) (z : ℂ) :
    (transferOfCos s z).im = (s-4)/2*z.im := by
  simp [transferOfCos, mul_im, div_ofNat_re, div_ofNat_im]

theorem angular_reflection (h : Amplitude p A B) (hs : 4 < s) (z : ℂ) :
    angular B s (-z) = B (bankSigns true false true) (s, transferOfCos s z) := by
  let σ : Channel → Channel
    | .s => .s
    | .t => .u
    | .u => .t
  let φ : Point → Point := fun q => (q.1, coordinate .u q)
  have hφ : Continuous φ := continuous_fst.prodMk (continuous_coordinate .u)
  have hσ : Function.Surjective σ := fun j => ⟨σ j, by cases j <;> rfl⟩
  have hcoord (j : Channel) (q : Point) : coordinate j (φ q) = coordinate (σ j) q := by
    cases j <;> simp [φ,coordinate,σ]
  have hp : ((s:ℂ),transferOfCos s z) ∉ domain :=
    fun hm => hm .s (by simpa [OnCut,coordinate] using hs.le)
  have hperm : bankSigns true false true ∘ σ = bankSigns true true false := by
    funext j
    cases j <;> rfl
  have he := bank_crossing h.boundary hφ hσ hcoord
    (fun q hq => (h.crossing q hq).2) (bankSigns true false true) hp
  rw [hperm] at he
  rw [angular, Function.comp_apply, transferOfCos_neg]
  exact he.symm

theorem angular_gap (h : Amplitude p A B) (hs : 4 < s) (ht : |t| ≤ angle s 4) :
    angular B s (-(t:ℂ)) = angular B s t := by
  have hd := sub_pos.mpr hs
  have h₁ (y : ℝ) (hy : y ≤ angle s 4) : (transferOfCos s y).re ≤ 4 := by
    rw [transferOfCos_re, ofReal_re]
    have hb : y - 1 ≤ 2 * 4 / (s-4) := by unfold angle at hy; linarith
    linarith only [(le_div_iff₀ hd).mp hb]
  have ht₁ := h₁ t (abs_le.mp ht).2
  have ht₂ := h₁ (-t) (by linarith [(abs_le.mp ht).1])
  rw [ofReal_neg,transferOfCos_neg] at ht₂
  have hp : ((s:ℂ),transferOfCos s t) ∉ domain :=
    fun hm => hm .s (by simpa [OnCut,coordinate] using hs.le)
  rw [angular_reflection h hs]
  refine bank_eq_of_open_lips h.boundary h.boundary hp ?_
  intro j _ hj
  cases j
  · rfl
  · exact (ht₁.not_gt hj).elim
  · exact (ht₂.not_gt hj).elim

theorem angular_physical (h : HasBankValues A B) (hs : 4 < s) (ht : t ∈ Icc (-1:ℝ) 1) :
    angular B s t = upperTrace B s ((s-4)/2*(t-1)) := by
  have hp : ((s:ℂ),(((s-4)/2*(t-1):ℝ):ℂ)) ∉ domain :=
    fun hm => hm .s (by simpa [OnCut,coordinate] using hs.le)
  rw [angular, Function.comp_apply, transferOfCos_real]
  refine bank_eq_of_open_lips h h hp ?_
  intro j _ hj
  cases j
  · rfl
  · rfl
  · simp [coordinate] at hj
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (show 0 ≤ t+1 by linarith [ht.1])]

theorem angular_jump (h : Amplitude p A B) (hs : 4 < s) (ht : 4 < t) :
    Dispersion.jump (angular B s) (angle s t) = 2 * I * transferJump B s t := by
  have hd := sub_pos.mpr hs
  have he : transferOfCos s (angle s t) = (t:ℂ) := by
    rw [transferOfCos_real, angle, add_sub_cancel_left]
    exact congrArg Complex.ofReal (by field_simp)
  have hp : ((s:ℂ),(t:ℂ)) ∉ domain :=
    fun hm => hm .s (by simpa [OnCut,coordinate] using hs.le)
  have hb : B (bankSigns true false true) (s,t) = B (bankSigns true false false) (s,t) := by
    refine bank_eq_of_open_lips h.boundary h.boundary hp ?_
    intro j _ hj
    cases j
    · rfl
    · rfl
    · simp [coordinate] at hj
      linarith
  rw [Dispersion.jump, angular_reflection h hs, he, hb, angular, Function.comp_apply, he,
    bankSlice, transferJump, tJump, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero I_ne_zero)]

theorem angular_slice (h : Amplitude p A B) (hp : 0 ≤ p) (hp' : p < 2) (hs : 4 < s) :
    ∃ C, Dispersion.Slice (angular B s) (angle s 4) p C := by
  obtain ⟨C, hC, hg⟩ := h.growth
  have hs₀ : 0 < s := by linarith
  have hd := sub_pos.mpr hs
  have ht (z : ℂ) (hz : transferOfCos s z ∈ transferDomain s) :
      DifferentiableAt ℂ (angular B s) z :=
    (((analyticOnNhd_bankSlice h.boundary h.holomorphic _ hs.le) _ hz).comp
      (show AnalyticAt ℂ (transferOfCos s) z by unfold transferOfCos; fun_prop)).differentiableAt
  refine ⟨C * (1+2*s)^p, angle_gt hs (by norm_num), ?_, ?_, ?_, fun t => angular_gap h hs,
    by positivity, hp, hp', ?_⟩
  · refine (continuousOn_closedFace h.boundary .s (bankSigns true true false)).comp
      (f := fun z => ((s:ℂ),transferOfCos s z)) (by unfold transferOfCos; fun_prop) ?_
    intro z hz
    have hz' : 0 ≤ (transferOfCos s z).im := by
      rw [transferOfCos_im]
      exact mul_nonneg (by positivity) hz
    refine ⟨by simpa [OnCut,coordinate] using hs.le, ?_⟩
    intro j
    cases j <;> simp [OnSide,coordinate,bankSigns,hz']
  · intro z hz
    have hz' : 0 < (transferOfCos s z).im := by
      rw [transferOfCos_im]
      exact mul_pos (by positivity) hz
    refine (ht z ?_).differentiableWithinAt
    exact ⟨fun h => hz'.ne' h.1, fun h => by
      have hv := h.1
      simp at hv
      linarith⟩
  · intro x hx
    apply ht
    change ¬ OnCut (transferOfCos s x) ∧ ¬ OnCut (4 - (s:ℂ) - transferOfCos s x)
    rw [← transferOfCos_neg s (x:ℂ)]
    constructor
    · intro h
      have he := h.2
      rw [transferOfCos_re, ofReal_re] at he
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hx.2)]
    · intro h
      have he := h.2
      rw [transferOfCos_re, neg_re, ofReal_re] at he
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (show -x-1 ≤ 0 by linarith [hx.1])]
  · intro z _ hz
    have hn : ((s:ℂ), transferOfCos s z) ∉ domain :=
      fun hm => hm .s (by simpa [OnCut,coordinate] using hs.le)
    have hb := bank_norm_le h.boundary hg (bankSigns true true false) hn
    have hnorm : ‖transferOfCos s z‖ ≤ (s-4)/2 * (‖z‖+1) := by
      rw [transferOfCos, norm_mul, norm_div, Complex.norm_ofNat,
        show (s:ℂ)-4 = ((s-4:ℝ):ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg hd.le]
      exact mul_le_mul_of_nonneg_left (by simpa using norm_sub_le z 1) (by positivity)
    simp only [Complex.norm_real, Real.norm_of_nonneg hs₀.le] at hb
    refine hb.trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg z)]
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hz hs₀.le]) hp

theorem integral_angle (hs : 4 < s) (g : ℝ → ℂ) :
    (∫ y in Ioi (angle s 4), g y) =
      ((2 / (s-4) : ℝ) : ℂ) * ∫ t in Ioi 4, g (angle s t) := by
  have hd := sub_pos.mpr hs
  have hm : StrictMono (angle s) := by
    intro x y hxy
    unfold angle
    gcongr
  have he : angle s '' Ioi 4 = Ioi (angle s 4) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hm ht
    · intro hy
      let t := (s-4)/2*(y-1)
      have ht : angle s t = y := by
        unfold angle t
        field_simp
        ring
      refine ⟨t,hm.lt_iff_lt.mp ?_,ht⟩
      rwa [ht]
  have hv : ∀ t ∈ Ioi (4:ℝ), HasDerivWithinAt (angle s) (2/(s-4)) (Ioi 4) t := by
    intro t _
    change HasDerivWithinAt (fun y : ℝ => 1 + 2*y/(s-4)) (2/(s-4)) (Ioi 4) t
    simpa only [mul_one] using
      ((((hasDerivAt_id' t).const_mul 2).div_const (s-4)).const_add 1).hasDerivWithinAt
  rw [← he, integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hv (hm.monotone.monotoneOn _) g]
  simp_rw [Complex.real_smul, integral_const_mul]

/-- Even-spin Froissart–Gribov projection in the fixed Atlas normalization.
The scalar subtraction is lost, hence this is not a formula at degree zero. -/
theorem Amplitude.inversion (h : Amplitude p A B) (hp : 0 ≤ p) (hp' : p < 2)
    (hs : 4 < s) (hn : Even n) (hn' : 2 ≤ n) : Inversion B s n := by
  obtain ⟨C,hf⟩ := angular_slice h hp hp' hs
  have he := hf.project hn (by omega)
  rw [integral_angle hs] at he
  let P := fun x : ℝ => (legendre n x : ℂ)
  let V := ∫ x in (-1:ℝ)..1, upperTrace B s ((s-4)/2*(x-1)) * P x
  let W := ∫ t in Ioi 4, (weightQ s n t : ℂ) * transferJump B s t
  have h₁ : (∫ x in (-1:ℝ)..1, angular B s x * P x) = V := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    rw [angular_physical h.boundary hs hx]
  have h₂ : (∫ t in Ioi 4, (2 * (qLeg n (angle s t) : ℂ)) *
      Dispersion.jump (angular B s) (angle s t)) = 4 * I * W := by
    unfold W
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [angular_jump h hs ht, weightQ]
    ring
  change (Real.pi:ℂ) * I * (∫ x in (-1:ℝ)..1, angular B s x * P x) = _ at he
  rw [h₁,h₂] at he
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd := sub_pos.mpr hs
  have hs₀ : 0 < s := by linarith
  have hv : Real.sqrt ((s-4)/s) / 4 * (2/(s-4)) * 4 / Real.pi = projectionFactor s := by
    rw [projectionFactor, Real.sqrt_div hd.le, Real.sqrt_mul hs₀.le]
    have hsp : 0 < Real.sqrt s := by positivity
    have hdp : 0 < Real.sqrt (s-4) := by positivity
    field_simp
    nlinarith [Real.sq_sqrt hd.le]
  rw [Inversion, partialWave_rescale B n hs.le, fg]
  change (↑(Real.sqrt ((s-4)/s) / 4) : ℂ) * V = (projectionFactor s : ℂ) * W
  rw [← hv, ofReal_div _ Real.pi, ofReal_mul _ (4:ℝ), ofReal_mul _ (2/(s-4):ℝ), ofReal_ofNat]
  calc
    _ = (↑(Real.sqrt ((s-4)/s) / 4) : ℂ) / (Real.pi * I) * (Real.pi * I * V) := by
      field_simp
    _ = _ := by
      rw [he]
      field_simp

end Froissart

end

namespace Froissart

open Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Assemble the low band without any independent inversion hypothesis. Only
the scalar defect, the spectral fixed point, and its extension remain. -/
theorem LowInput.of_defect {A C : Point → ℂ} {B D : Trace} {p ε : ℝ}
    (h : Amplitude p A B) (h' : Amplitude p C D) (hp : 0 ≤ p) (hp' : p < 2)
    (hscalar : ∀ s ∈ Ioc (4:ℝ) (35/2), (partialWave (ε • B + D) 0 s).im -
      ‖partialWave (ε • B + D) 0 s‖ ^ 2 = ε * (partialWave B 0 s).im)
    (hm : ∀ s ∈ Ioc (4:ℝ) 17, ∀ t : ℝ, 4 < t → difference ε B D s t = 0)
    (hd : ∀ s ∈ Ioc (17:ℝ) (35/2), ∀ t : ℝ, 4 < t → 0 ≤ difference ε B D s t) :
    LowInput B D ε :=
  ⟨hscalar, fun _ hs _ hn hn' =>
    ⟨((h.smul ε).add h').inversion hp hp' hs.1 hn hn',
      h'.inversion hp hp' hs.1 hn hn'⟩, hm, hd⟩

end Froissart
