module

public import Froissart.Wave
public import Froissart.CauchyJump
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The optical coefficient of the delayed forward summand

At the forward point the subtracted logarithm is L(1). With the argument
approaching the negative real axis from below the imaginary part is −π.
We first compute the exact coefficient from the main term and an o(1)
remainder in the logarithmic profile. Then we obtain the required remainder
and bank limit for any probability measure carried by [18,19].

The last section computes the removable zero-transfer value and the
intercept derivative of its average. A complete analytic seed and bounds
for the other two transfer terms are separate inputs.
-/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedForward

/-- H₀ = h₀ − iπ on the upper physical bank. -/
def phase (h : ℝ) : ℂ := (h : ℂ) - π * Complex.I

/-- Zero-transfer summand after the intercept differentiation.
Here d = γ'(0), m is the mean of the λ distribution, and β(0) = 1. -/
def principal (d m : ℝ) (H : ℂ) : ℂ :=
  -((d : ℂ) * m) * Complex.exp (H / 2) * (H ^ 2 + (π : ℂ) ^ 2)

def coefficient (d m L : ℝ) : ℝ := 32 * π * d * m * Real.exp (-L / 2)

variable {d m L s : ℝ}

theorem coefficient_pos (hd : 0 < d) (hm : 0 < m) (L : ℝ) : 0 < coefficient d m L := by
  unfold coefficient
  positivity

theorem beta_zero {T : ℝ} (hT : 0 < T) (M : ℕ) :
    (2 * √T / (√T + √(T - 0))) ^ (2 * M) = 1 := by
  rw [sub_zero, ← two_mul, div_self (by positivity), one_pow]

theorem exp_phase (h : ℝ) :
    Complex.exp (phase h / 2) = (Real.exp (h / 2) : ℂ) * (-Complex.I) := by
  rw [show phase h / 2 = ((h / 2 : ℝ) : ℂ) + (-(π : ℂ) / 2 * Complex.I) by
        unfold phase; push_cast; ring,
    Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, Complex.ofReal_exp]

/-- The π² in F₀ cancels the real part of (−iπ)² exactly. -/
theorem principal_im (d m h : ℝ) :
    (principal d m (phase h)).im = d * m * Real.exp (h / 2) * h ^ 2 := by
  rw [principal, exp_phase]
  simp only [phase, sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem continuous_principal (d m : ℝ) : Continuous (principal d m) := by
  unfold principal
  fun_prop

/-- The kinematic normalization tends to one from the physical side. -/
theorem kinematic_limit :
    Tendsto (fun s : ℝ ↦ √(s * (s - 4)) / s) atTop (𝓝 1) := by
  have he : Tendsto (fun s : ℝ ↦ 1 - 4 / s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.const_div_atTop (4 : ℝ))
  have hh := he.sqrt
  rw [Real.sqrt_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [show 1 - 4 / s = s * (s - 4) / s ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]

variable {u : ℝ → ℝ}

/-- Only an additive o(1) error in the logarithm is needed. -/
theorem principal_limit (hu : Tendsto (fun s ↦ u s - 2 * log s) atTop (𝓝 (-L))) (d m : ℝ) :
    Tendsto (fun s ↦ (principal d m (phase (u s))).im / s / (log s) ^ 2)
      atTop (𝓝 (4 * d * m * Real.exp (-L / 2))) := by
  have he : Tendsto (fun s ↦ Real.exp (u s / 2) / s) atTop (𝓝 (Real.exp (-L / 2))) := by
    refine (hu.div_const 2).rexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [show (u s - 2 * log s) / 2 = u s / 2 - log s by ring, Real.exp_sub, Real.exp_log hs]
  have hr : Tendsto (fun s ↦ u s / log s) atTop (𝓝 2) := by
    have ht := (hu.div_atTop Real.tendsto_log_atTop).add_const 2
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hl := Real.log_pos hs
    field_simp
    <;> ring
  rw [show 4 * d * m * Real.exp (-L / 2) = d * m * Real.exp (-L / 2) * (2 : ℝ) ^ 2 by ring]
  refine ((he.const_mul (d * m)).mul (hr.pow 2)).congr' (Eventually.of_forall fun s ↦ ?_)
  rw [principal_im, div_pow]
  ring

/-- An O(s) error in the forward trace is harmless. In particular either
crossed summand may be merely bounded. -/
theorem optical_limit {B : Bank → Point → ℂ}
    (hu : Tendsto (fun s ↦ u s - 2 * log s) atTop (𝓝 (-L)))
    (hb : ∀ᶠ s : ℝ in atTop, ‖upperTrace B s 0 - principal d m (phase (u s))‖ ≤ s) :
    Tendsto (fun s ↦ crossSection B s / (log s) ^ 2) atTop (𝓝 (coefficient d m L)) := by
  have hl : Tendsto (fun s : ℝ ↦ (log s) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop
  have herr : Tendsto (fun s ↦ ((upperTrace B s 0).im -
      (principal d m (phase (u s))).im) / s / (log s) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hl.const_div_atTop 1)
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with s h hs
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg _), norm_div, Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs, ← Complex.sub_im]
    exact div_le_div_of_nonneg_right
      ((div_le_one hs).mpr ((Complex.abs_im_le_norm _).trans h)) (sq_nonneg _)
  have ht := (herr.add (principal_limit hu d m)).const_mul (8 * π)
  have hall := ht.div kinematic_limit one_ne_zero
  rw [zero_add, div_one, show 8 * π * (4 * d * m * Real.exp (-L / 2)) =
    coefficient d m L by unfold coefficient; ring] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_gt_atTop (4 : ℝ)] with s hs
  have hs₀ : 0 < s := by linarith
  have hden : 0 < √(s * (s - 4)) := Real.sqrt_pos.mpr (mul_pos hs₀ (sub_pos.mpr hs))
  have hlog : 0 < log s := Real.log_pos (by linarith)
  rw [crossSection]
  field_simp
  <;> ring

/-! ## Compact smearing in the real logarithmic profile -/

/-- Any probability measure on the prescribed window is allowed for these
forward estimates. Its other boundary regularity is a separate issue. -/
def OnWindow (μ : Measure ℝ) : Prop := ∀ᵐ x ∂μ, x ∈ Icc (18 : ℝ) 19

def realLog (μ : Measure ℝ) (v : ℝ) : ℝ := ∫ x, log (x - v) ∂μ

def profile (μ : Measure ℝ) (s : ℝ) : ℝ :=
  realLog μ s + realLog μ (4 - s) - realLog μ 1

/-- Elementary logarithmic estimate valid on either translate of the window. -/
theorem log_error {y : ℝ} (hs : 38 ≤ s) (hl : s - 19 ≤ y) (hr : y ≤ s + 19) :
    |log y - log s| ≤ 38 / s := by
  have hy : 0 < y := by linarith
  have hs₀ : 0 < s := by linarith
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hs₀ hy)
    rw [Real.log_div hs₀.ne' hy.ne', div_sub_one hy.ne'] at h
    have hh : (s - y) / y ≤ 38 / s := by
      rw [div_le_div_iff₀ hy hs₀]
      linarith only [hs, hl, mul_le_mul_of_nonneg_right (by linarith : s - y ≤ 19) hs₀.le]
    linarith only [h, hh]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hs₀)
    rw [Real.log_div hy.ne' hs₀.ne', div_sub_one hs₀.ne'] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith) hs₀.le)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- L(1) is an ordinary integral of a bounded real function on the smearing
window. Its bounds also give independent control of the exponential factor. -/
theorem OnWindow.realLog_one (hμ : OnWindow μ) :
    Integrable (fun x : ℝ ↦ log (x - 1)) μ ∧
      realLog μ 1 ∈ Icc (Real.log 17) (Real.log 18) := by
  have hh : ∀ᵐ x ∂μ, log (x - 1) ∈ Icc (Real.log 17) (Real.log 18) := by
    filter_upwards [hμ] with x hx
    exact ⟨Real.log_le_log (by norm_num) (by linarith [hx.1]),
      Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])⟩
  have hi : Integrable (fun x : ℝ ↦ log (x - 1)) μ := by
    refine (integrable_const (Real.log 18)).mono'
      (Real.measurable_log.comp (measurable_id.sub_const 1)).aestronglyMeasurable ?_
    filter_upwards [hh] with x hx
    rw [Real.norm_of_nonneg ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 17)).trans hx.1)]
    exact hx.2
  have hl := integral_mono_ae (integrable_const (Real.log 17)) hi (hh.mono fun _ hx ↦ hx.1)
  have hr := integral_mono_ae hi (integrable_const (Real.log 18)) (hh.mono fun _ hx ↦ hx.2)
  simp only [integral_const, probReal_univ, one_smul] at hl hr
  exact ⟨hi, hl, hr⟩

theorem OnWindow.translate (hμ : OnWindow μ) (hs : 38 ≤ s) {v : ℝ}
    (hv : v = s ∨ v = 4 - s) :
    Integrable (fun x ↦ log (x - v)) μ ∧ |realLog μ v - log s| ≤ 38 / s := by
  have hb : ∀ᵐ x ∂μ, ‖log (x - v) - log s‖ ≤ 38 / s := by
    filter_upwards [hμ] with x hx
    rw [Real.norm_eq_abs, ← Real.log_abs (x - v)]
    rcases hv with hv | hv
    · subst v
      rw [abs_of_nonpos (by linarith [hx.2] : x - s ≤ 0)]
      exact log_error hs (by linarith [hx.2]) (by linarith [hx.1])
    · subst v
      rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - (4 - s))]
      exact log_error hs (by linarith [hx.1]) (by linarith [hx.2])
  have hi : Integrable (fun x ↦ log (x - v) - log s) μ :=
    (integrable_const _).mono'
      ((Real.measurable_log.comp (measurable_id.sub_const v)).sub_const _).aestronglyMeasurable hb
  have hf : Integrable (fun x ↦ log (x - v)) μ := by
    simpa only [Pi.add_apply, sub_add_cancel] using hi.add (integrable_const (log s))
  have hh := norm_integral_le_of_norm_le_const hb
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul, mul_one,
    Real.norm_eq_abs] at hh
  exact ⟨hf, hh⟩

/-- Quantitative version of h₀(s) = 2 log s − L(1) + O(1/s). -/
theorem OnWindow.profile_error (hμ : OnWindow μ) (hs : 38 ≤ s) :
    |profile μ s - 2 * log s - (-realLog μ 1)| ≤ 76 / s := by
  have ha := (hμ.translate hs (Or.inl (rfl : s = s))).2
  have hb := (hμ.translate hs (Or.inr (rfl : 4 - s = 4 - s))).2
  rw [profile, abs_le, show (76 : ℝ) / s = 38 / s + 38 / s by ring]
  constructor <;> linarith only [(abs_le.mp ha).1, (abs_le.mp ha).2,
    (abs_le.mp hb).1, (abs_le.mp hb).2]

theorem OnWindow.profile_limit (hμ : OnWindow μ) :
    Tendsto (fun s ↦ profile μ s - 2 * log s) atTop (𝓝 (-realLog μ 1)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (tendsto_id.const_div_atTop (76 : ℝ))
  filter_upwards [eventually_ge_atTop (38 : ℝ)] with s hs
  rw [Real.dist_eq]
  exact hμ.profile_error hs

/-! ## The actual upper limit of the complex smearing -/

def smear (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ x, Complex.log ((x : ℂ) - z) ∂μ

/-- The full logarithmic expression evaluated at (z,0,4−z). -/
def forwardH (μ : Measure ℝ) (z : ℂ) : ℂ := smear μ z + smear μ (4 - z) - smear μ 1

private theorem OnWindow.smear_tendsto (hμ : OnWindow μ)
    {v : ℝ} {l : Filter ℂ} [l.IsCountablyGenerated] (hv : l ≤ 𝓝 (v : ℂ))
    (hsep : ∀ x ∈ Icc (18 : ℝ) 19, 2 ≤ |x - v|)
    {f : ℝ → ℂ} (hf : ∀ x ∈ Icc (18 : ℝ) 19,
      Tendsto (fun z : ℂ ↦ Complex.log ((x : ℂ) - z)) l (𝓝 (f x))) :
    Tendsto (smear μ) l (𝓝 (∫ x, f x ∂μ)) := by
  have hw : ∀ᵐ x ∂μ, x ∈ Icc (18 : ℝ) 19 := hμ
  unfold smear
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 20 + |v| + π)
    (Eventually.of_forall fun z ↦
      (Complex.measurable_log.comp (Complex.measurable_ofReal.sub_const z)).aestronglyMeasurable)
    ?_ (integrable_const _) (hw.mono hf)
  have ht : Tendsto (fun z : ℂ ↦ z) l (𝓝 (v : ℂ)) := tendsto_id.mono_left hv
  filter_upwards [ht (Metric.ball_mem_nhds (v : ℂ) (show (0 : ℝ) < 1 by norm_num))] with z hz
  have hz₀ : ‖z - (v : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  filter_upwards [hμ] with x hx
  have hlo : 1 ≤ ‖(x : ℂ) - z‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) z v
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    linarith only [h, hz₀, hsep x hx]
  have hhi : ‖(x : ℂ) - z‖ ≤ 20 + |v| := by
    have h := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) v z
    have hb := norm_sub_le (x : ℂ) v
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)] at hb
    rw [norm_sub_rev (v : ℂ) z] at h
    linarith only [h, hb, hz₀, hx.2]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hlo)]
  exact add_le_add
    ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hlo)).trans
      ((sub_le_self _ zero_le_one).trans hhi)) (Complex.abs_arg_le_pi _)

omit [IsProbabilityMeasure μ] in
theorem OnWindow.smear_below (hμ : OnWindow μ) {v : ℝ} (hv : v < 18) :
    smear μ v = (realLog μ v : ℂ) := by
  rw [smear, realLog, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with x hx
  rw [← Complex.ofReal_sub, Complex.ofReal_log (by linarith [hx.1] : 0 ≤ x - v)]

theorem OnWindow.continuous_below (hμ : OnWindow μ) {v : ℝ} (hv : v ≤ 16) :
    ContinuousAt (smear μ) (v : ℂ) := by
  refine hμ.smear_tendsto (v := v) le_rfl ?_
    (f := fun x ↦ Complex.log ((x : ℂ) - v)) ?_
  · intro x hx
    exact (by linarith [hx.1] : (2 : ℝ) ≤ x - v).trans (le_abs_self _)
  · intro x hx
    exact (tendsto_const_nhds.sub tendsto_id).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by
        rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
        linarith [hx.1])))

/-- x−z approaches the lower lip of the negative real axis, so the sign of
the imaginary constant is negative even though z is on the upper bank. -/
theorem OnWindow.smear_upper (hμ : OnWindow μ) (hs : 38 ≤ s) :
    Tendsto (smear μ) (𝓝[Cauchy.openHalf true] (s : ℂ)) (𝓝 (phase (realLog μ s))) := by
  let f := fun x : ℝ ↦ phase (log (x - s))
  have hi : Integrable (fun x ↦ (log (x - s) : ℂ)) μ :=
    (hμ.translate hs (Or.inl (rfl : s = s))).1.ofReal
  have he : (∫ x, f x ∂μ) = phase (realLog μ s) := by
    unfold f phase realLog
    rw [integral_sub hi (integrable_const _), integral_complex_ofReal, integral_const,
      probReal_univ, one_smul]
  rw [← he]
  refine hμ.smear_tendsto (v := s) nhdsWithin_le_nhds ?_ ?_
  · intro x hx
    rw [abs_of_nonpos (by linarith [hx.2] : x - s ≤ 0)]
    linarith [hx.2]
  intro x hx
  have hre : ((x : ℂ) - s).re < 0 := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    linarith [hx.2]
  have him : ((x : ℂ) - s).im = 0 := by simp
  have ht : Tendsto (fun z : ℂ ↦ (x : ℂ) - z) (𝓝[Cauchy.openHalf true] (s : ℂ))
      (𝓝[{w : ℂ | w.im < 0}] ((x : ℂ) - s)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change ((x : ℂ) - z).im < 0
    rw [Complex.sub_im, Complex.ofReal_im]
    exact sub_neg.mpr (show 0 < z.im from hz)
  have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp ht
  have hn : ‖(x : ℂ) - s‖ = |x - s| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Function.comp_def, hn, Real.log_abs, f, phase] using hlog

theorem OnWindow.forwardH_upper (hμ : OnWindow μ) (hs : 38 ≤ s) :
    Tendsto (forwardH μ) (𝓝[Cauchy.openHalf true] (s : ℂ)) (𝓝 (phase (profile μ s))) := by
  have ht : Tendsto (fun z : ℂ ↦ 4 - z) (𝓝[Cauchy.openHalf true] (s : ℂ))
      (𝓝 ((4 - s : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat]
    exact tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h := ((hμ.smear_upper hs).add
    ((hμ.continuous_below (show 4 - s ≤ 16 by linarith)).tendsto.comp ht)).sub_const (smear μ 1)
  have hone : smear μ 1 = (realLog μ 1 : ℂ) := by
    simpa only [Complex.ofReal_one] using hμ.smear_below (by norm_num : (1 : ℝ) < 18)
  have he : phase (realLog μ s) + smear μ ((4 - s : ℝ) : ℂ) - smear μ 1 =
      phase (profile μ s) := by
    rw [hone, hμ.smear_below (show 4 - s < 18 by linarith)]
    unfold phase profile
    push_cast
    ring
  rw [he] at h
  exact h

/-! ## Relating the forward limit to the same amplitude as the Atlas trace -/

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

theorem forward_bank (h : HasBankValues A B) (hs : 4 ≤ s) :
    Tendsto (fun z : ℂ ↦ A (z, 0)) (𝓝[Cauchy.openHalf true] (s : ℂ))
      (𝓝 (upperTrace B s 0)) := by
  have hp : ((s : ℂ), (0 : ℂ)) ∉ domain :=
    fun h' ↦ h' .s (by simpa [coordinate, OnCut] using hs)
  have ht : Tendsto (fun z : ℂ ↦ (z, (0 : ℂ))) (𝓝[Cauchy.openHalf true] (s : ℂ))
      (𝓝[approachSet (fun _ ↦ true) ((s : ℂ), 0)] ((s : ℂ), 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hi : 0 < z.im := hz
    constructor
    · intro j
      cases j <;> simp [OnCut, coordinate, hi.ne']
    · intro j hj
      cases j
      · exact hi.le
      · simp [OnCut, coordinate] at hj
      · simp [OnCut, coordinate] at hj
        linarith
  simpa only [upperTrace, Complex.ofReal_zero, Function.comp_def] using
    (h.limit (fun _ ↦ true) _ hp).comp ht

/-- An eventually bounded remainder in the interior suffices. No independent
boundary values for the two crossed terms are assumed. -/
theorem OnWindow.limit_of_remainder (hμ : OnWindow μ) (h : HasBankValues A B)
    {M : ℝ} (hr : ∀ᶠ s : ℝ in atTop, ∀ᶠ z in 𝓝[Cauchy.openHalf true] (s : ℂ),
      ‖A (z, 0) - principal d m (forwardH μ z)‖ ≤ M) :
    Tendsto (fun s ↦ crossSection B s / (log s) ^ 2) atTop
      (𝓝 (coefficient d m (realLog μ 1))) := by
  apply optical_limit hμ.profile_limit
  filter_upwards [hr, eventually_ge_atTop (38 : ℝ), eventually_ge_atTop M] with s hR hs hsM
  have hlim := ((forward_bank h (by linarith : 4 ≤ s)).sub
    (((continuous_principal d m).tendsto _).comp (hμ.forwardH_upper hs))).norm
  have := (Cauchy.to_upper s).neBot
  exact (le_of_tendsto hlim hR).trans hsM

/-- The usual two crossed summands can use different bounds. Their sum
is estimated before any approach to the real axis. -/
theorem OnWindow.limit_of_two (hμ : OnWindow μ) (h : HasBankValues A B)
    (R S : ℂ → ℂ) {M N : ℝ}
    (he : ∀ᶠ s : ℝ in atTop, ∀ᶠ z in 𝓝[Cauchy.openHalf true] (s : ℂ),
      A (z, 0) = principal d m (forwardH μ z) + R z + S z)
    (hr : ∀ᶠ s : ℝ in atTop, ∀ᶠ z in 𝓝[Cauchy.openHalf true] (s : ℂ), ‖R z‖ ≤ M)
    (ht : ∀ᶠ s : ℝ in atTop, ∀ᶠ z in 𝓝[Cauchy.openHalf true] (s : ℂ), ‖S z‖ ≤ N) :
    Tendsto (fun s ↦ crossSection B s / (log s) ^ 2) atTop
      (𝓝 (coefficient d m (realLog μ 1))) := by
  apply hμ.limit_of_remainder h (M := M + N)
  filter_upwards [he, hr, ht] with s he' hr' ht'
  filter_upwards [he', hr', ht'] with z hz hz' hz''
  rw [hz, add_assoc, add_sub_cancel_left]
  exact (norm_add_le _ _).trans (add_le_add hz' hz'')

/-! ## The two scalar factors in the coefficient -/

/-- Complex trajectory of the delayed seed, with a = √T. -/
def trajectory (g a : ℝ) (z : ℂ) : ℂ :=
  (g : ℂ) * (((√a : ℂ) - Complex.sqrt (a - z)) / ((√a : ℂ) + Complex.sqrt (a - z)))

open scoped ComplexOrder in
theorem trajectory_deriv (g : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (trajectory g a) ((g / (4 * a) : ℝ) : ℂ) 0 := by
  let x : ℂ := (√a : ℂ)
  let w := fun z : ℂ ↦ Complex.sqrt (a - z)
  have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have hx₂ : x ^ 2 = a := by
    unfold x
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
  have hw₀ : w 0 = x := by
    unfold w x
    rw [sub_zero, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ha.le), Complex.ofReal_re]
  have hcut : (a : ℂ) - 0 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ha))
  have hw : DifferentiableAt ℂ w 0 :=
    (Complex.differentiableAt_sqrt hcut).comp 0
      ((hasDerivAt_id' (0 : ℂ)).const_sub (a : ℂ)).differentiableAt
  have hsq : w ^ 2 = fun z : ℂ ↦ (a : ℂ) - z := by
    funext z
    change Complex.sqrt ((a : ℂ) - z) ^ 2 = (a : ℂ) - z
    exact Complex.cpow_ofNat_inv_pow _ 2
  have h₂ := hw.hasDerivAt.pow 2
  rw [hsq] at h₂
  have hder : 2 * x * deriv w 0 = -1 := by
    simpa [hw₀] using h₂.unique ((hasDerivAt_id' (0 : ℂ)).const_sub (a : ℂ))
  have hn : x + w 0 ≠ 0 := by
    rw [hw₀, ← two_mul]
    exact mul_ne_zero two_ne_zero hx
  have hd : HasDerivAt (trajectory g a)
      ((g : ℂ) * ((-deriv w 0 * (x + w 0) - (x - w 0) * deriv w 0) / (x + w 0) ^ 2)) 0 :=
    ((hw.hasDerivAt.const_sub x).div (hw.hasDerivAt.const_add x) hn).const_mul (g : ℂ)
  have hnum : -deriv w 0 * (x + x) - (x - x) * deriv w 0 = 1 := by
    linear_combination -hder
  have hden : (x + x) ^ 2 = 4 * (a : ℂ) := by rw [← hx₂]; ring
  rw [hw₀, hnum, hden, ← mul_div_assoc, mul_one] at hd
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact hd

theorem mean_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (1 : ℝ) 2) : Integrable (fun x : ℝ ↦ x) ν := by
  refine (integrable_const (2 : ℝ)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_of_nonneg (zero_le_one.trans hx.1)]
  exact hx.2

theorem mean_mem {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (1 : ℝ) 2) : (∫ x, x ∂ν) ∈ Icc (1 : ℝ) 2 := by
  have hi := mean_integrable hν
  have h₁ := integral_mono_ae (integrable_const (1 : ℝ)) hi (hν.mono fun _ hx ↦ hx.1)
  have h₂ := integral_mono_ae hi (integrable_const (2 : ℝ)) (hν.mono fun _ hx ↦ hx.2)
  simp only [integral_const, probReal_univ, one_smul] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- With the chosen trajectory and any λ probability distribution on [1,2],
the coefficient kept after completion by a bounded forward remainder is positive. -/
theorem selected_coefficient_pos (μ : Measure ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (1 : ℝ) 2) :
    0 < coefficient ((1 / 2000) / (4 * √17)) (∫ x, x ∂ν) (realLog μ 1) :=
  coefficient_pos (by positivity) (zero_lt_one.trans_le (mean_mem hν).1) _

/-! ## Passage from the normalized manuscript density to a probability measure -/

def densityMeasure (σ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (σ x))

variable {σ : ℝ → ℝ}

theorem density_probability (hi : Integrable σ) (hn : ∀ x, 0 ≤ σ x)
    (h₁ : (∫ x, σ x) = 1) : IsProbabilityMeasure (densityMeasure σ) := by
  refine ⟨?_⟩
  rw [densityMeasure, withDensity_apply _ measurableSet_univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), h₁, ENNReal.ofReal_one]

theorem density_support (hm : Measurable σ) {J : Set ℝ} (hs : Function.support σ ⊆ J) :
    ∀ᵐ x ∂densityMeasure σ, x ∈ J := by
  unfold densityMeasure
  rw [ae_withDensity_iff (ENNReal.measurable_ofReal.comp hm)]
  refine Eventually.of_forall fun x hx ↦ hs ?_
  exact fun hz ↦ hx (by simp [hz])

theorem smear_density (hm : Measurable σ) (hn : ∀ x, 0 ≤ σ x) (z : ℂ) :
    smear (densityMeasure σ) z = ∫ x : ℝ, (σ x : ℂ) * Complex.log ((x : ℂ) - z) := by
  rw [smear, densityMeasure, integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hm) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hn x), Complex.real_smul])

theorem realLog_density (hm : Measurable σ) (hn : ∀ x, 0 ≤ σ x) (v : ℝ) :
    realLog (densityMeasure σ) v = ∫ x : ℝ, σ x * log (x - v) := by
  rw [realLog, densityMeasure, integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hm) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hn x), smul_eq_mul])

/-- A nonnegative normalized smearing with the manuscript support. The
coefficient is expressed in the original Lebesgue integral convention. -/
theorem limit_of_density (hm : Measurable σ) (hi : Integrable σ) (hn : ∀ x, 0 ≤ σ x)
    (h₁ : (∫ x, σ x) = 1) (hs : Function.support σ ⊆ Icc (18 : ℝ) 19)
    (h : HasBankValues A B) {M : ℝ}
    (hr : ∀ᶠ s : ℝ in atTop, ∀ᶠ z in 𝓝[Cauchy.openHalf true] (s : ℂ),
      ‖A (z, 0) - principal d m (forwardH (densityMeasure σ) z)‖ ≤ M) :
    Tendsto (fun s ↦ crossSection B s / (log s) ^ 2) atTop
      (𝓝 (coefficient d m (∫ x : ℝ, σ x * log (x - 1)))) := by
  letI := density_probability hi hn h₁
  have hw : OnWindow (densityMeasure σ) := density_support hm hs
  rw [← realLog_density hm hn 1]
  exact hw.limit_of_remainder h hr

/-! ## The removable quotient and intercept derivative at zero transfer -/

def numerator (H v : ℂ) : ℂ := Complex.exp ((1 + v) * (H / 2))

def denominator (v : ℂ) : ℂ := Complex.cos (v * ((π : ℂ) / 2))

def sine (v : ℂ) : ℂ := Complex.sin (v * ((π : ℂ) / 2))

/-- The intercept r and the trajectory z enter Γ only through v = r + z. -/
def gammaTerm (H v : ℂ) : ℂ := -(numerator H v / denominator v)

theorem gammaTerm_eq (H r z : ℂ) :
    gammaTerm H (r + z) =
      -Complex.exp ((1 + r + z) * H / 2) / Complex.cos ((π : ℂ) * (r + z) / 2) := by
  rw [gammaTerm, numerator, denominator, neg_div,
    show (1 + (r + z)) * (H / 2) = (1 + r + z) * H / 2 by ring,
    show (r + z) * ((π : ℂ) / 2) = (π : ℂ) * (r + z) / 2 by ring]

def gammaSlope (H v : ℂ) : ℂ :=
  -((numerator H v * (H / 2) * denominator v -
    numerator H v * (-sine v * ((π : ℂ) / 2))) / denominator v ^ 2)

theorem numerator_deriv (H v : ℂ) :
    HasDerivAt (numerator H) (numerator H v * (H / 2)) v := by
  simpa only [numerator, one_mul] using
    ((((hasDerivAt_id' v).const_add 1).mul_const (H / 2)).cexp)

theorem denominator_deriv (v : ℂ) :
    HasDerivAt denominator (-sine v * ((π : ℂ) / 2)) v := by
  simpa only [denominator, sine, one_mul] using
    ((hasDerivAt_id' v).mul_const ((π : ℂ) / 2)).ccos

theorem sine_deriv (v : ℂ) :
    HasDerivAt sine (denominator v * ((π : ℂ) / 2)) v := by
  simpa only [denominator, sine, one_mul] using
    ((hasDerivAt_id' v).mul_const ((π : ℂ) / 2)).csin

theorem gammaTerm_deriv (H v : ℂ) (hv : denominator v ≠ 0) :
    HasDerivAt (gammaTerm H) (gammaSlope H v) v :=
  ((numerator_deriv H v).div (denominator_deriv v) hv).neg

/-- The second derivative contributes the positive π² term from the secant. -/
theorem gammaSlope_deriv_zero (H : ℂ) :
    HasDerivAt (gammaSlope H)
      (-(Complex.exp (H / 2) * ((H / 2) ^ 2 + ((π : ℂ) / 2) ^ 2))) 0 := by
  have he := numerator_deriv H 0
  have hc := denominator_deriv 0
  have hs := sine_deriv 0
  have hn := ((he.mul_const (H / 2)).mul hc).sub
    (he.mul (hs.neg.mul_const ((π : ℂ) / 2)))
  have hne : (denominator ^ 2) 0 ≠ 0 := by simp [denominator]
  refine (hn.div (hc.pow 2) hne).neg.congr_deriv ?_
  simp [numerator, denominator, sine]
  <;> ring

/-- The odd divided difference in the variable w before substituting w = √v. -/
def divided (γ : ℂ → ℂ) (H r : ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  (gammaTerm H (r + a * γ w) - gammaTerm H (r + a * γ (-w))) / w

variable {γ : ℂ → ℂ} {r : ℂ}

theorem divided_limit (hγ : HasDerivAt γ (d : ℂ) 0) (h₀ : γ 0 = 0)
    (H : ℂ) (hr : denominator r ≠ 0) (a : ℝ) :
    Tendsto (divided γ H r a) (𝓝[≠] 0)
      (𝓝 ((a : ℂ) * (2 * d * gammaSlope H r))) := by
  let g := fun w : ℂ ↦ gammaTerm H (r + a * γ w)
  let q := gammaSlope H r * ((a : ℂ) * d)
  have hs : HasDerivAt (gammaTerm H) (gammaSlope H r) (r + a * γ 0) := by
    simpa only [h₀, mul_zero, add_zero] using gammaTerm_deriv H r hr
  have hg : HasDerivAt g q 0 :=
    hs.comp 0 ((hγ.const_mul (a : ℂ)).const_add r)
  have hg' : HasDerivAt g q (-0) := by simpa only [neg_zero] using hg
  have hneg : HasDerivAt (fun w : ℂ ↦ g (-w)) (q * -1) 0 :=
    hg'.comp 0 (hasDerivAt_id' (0 : ℂ)).neg
  have ht := (hg.sub hneg).tendsto_slope_zero
  rw [show q - q * -1 = (a : ℂ) * (2 * d * gammaSlope H r) by unfold q; ring] at ht
  refine ht.congr' (Eventually.of_forall fun w ↦ ?_)
  simp only [Pi.sub_apply, zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul,
    divided, g, div_eq_inv_mul]

private theorem sqrt_punctured :
    Tendsto Complex.sqrt (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  have hs (z : ℂ) : Complex.sqrt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [norm_zero] using (continuous_norm.tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    have hu := ht.sqrt
    rw [Real.sqrt_zero] at hu
    refine hu.congr' (Eventually.of_forall fun z ↦ ?_)
    have he := congrArg norm (hs z)
    rw [norm_pow] at he
    rw [dist_zero_right, ← he, Real.sqrt_sq (norm_nonneg _)]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change Complex.sqrt z ≠ 0
    intro he
    exact hz (show z = 0 by simpa [he] using (hs z).symm)

/-- Define Φ(H,0;a) by the actual limit in v, not by substituting zero into a
totalized quotient. -/
def removed (γ : ℂ → ℂ) (H r : ℂ) (a : ℝ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (fun v ↦ divided γ H r a (Complex.sqrt v))

theorem removed_eq (hγ : HasDerivAt γ (d : ℂ) 0) (h₀ : γ 0 = 0)
    (H : ℂ) (hr : denominator r ≠ 0) (a : ℝ) :
    removed γ H r a = (a : ℂ) * (2 * d * gammaSlope H r) :=
  ((divided_limit hγ h₀ H hr a).comp sqrt_punctured).limUnder_eq

def average (γ : ℂ → ℂ) (ν : Measure ℝ) (H r : ℂ) : ℂ := ∫ a, removed γ H r a ∂ν

/-- The removable value is exactly linear in λ. Hence we can integrate it
before differentiating in the intercept. -/
theorem average_eq {ν : Measure ℝ} (hi : Integrable (fun a : ℝ ↦ a) ν)
    (hγ : HasDerivAt γ (d : ℂ) 0) (h₀ : γ 0 = 0) (H : ℂ) (hr : denominator r ≠ 0) :
    Integrable (removed γ H r) ν ∧
    average γ ν H r = ((↑(∫ a, a ∂ν) : ℂ) * (2 * d)) * gammaSlope H r := by
  have he : removed γ H r = fun a ↦ (a : ℂ) * (2 * d * gammaSlope H r) :=
    funext (removed_eq hγ h₀ H hr)
  have hi' : Integrable (fun a : ℝ ↦ (a : ℂ)) ν := hi.ofReal
  unfold average
  rw [he]
  refine ⟨hi'.mul_const _, ?_⟩
  rw [integral_mul_const, integral_complex_ofReal]
  ring

theorem average_deriv {ν : Measure ℝ} (hi : Integrable (fun a : ℝ ↦ a) ν)
    (hγ : HasDerivAt γ (d : ℂ) 0) (h₀ : γ 0 = 0) (H : ℂ) :
    HasDerivAt (average γ ν H) (principal d (∫ a, a ∂ν) H / 2) 0 := by
  let m := ∫ a, a ∂ν
  have hc : ∀ᶠ r in 𝓝 (0 : ℂ), denominator r ≠ 0 :=
    (denominator_deriv 0).continuousAt.eventually_ne (by simp [denominator])
  have he : average γ ν H =ᶠ[𝓝 (0 : ℂ)]
      fun r ↦ ((m : ℂ) * (2 * d)) * gammaSlope H r :=
    hc.mono fun _ hr ↦ (average_eq hi hγ h₀ H hr).2
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine ((gammaSlope_deriv_zero H).const_mul ((m : ℂ) * (2 * d))).congr_deriv ?_
  unfold m principal
  ring

open scoped ComplexOrder in
theorem trajectory_zero (g : ℝ) {a : ℝ} (ha : 0 < a) : trajectory g a 0 = 0 := by
  rw [trajectory, sub_zero, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ha.le),
    Complex.ofReal_re, sub_self, zero_div, mul_zero]

/-- The normalized forward value from the original derivative prescription
is exactly the principal expression used above. No derivative of a singular
integral or interchange of a limit with the λ integral occurs here. -/
theorem intercept_formula {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Icc (1 : ℝ) 2) {T : ℝ} (hT : 0 < T)
    (g : ℝ) (M : ℕ) (H : ℂ) :
    (2 : ℂ) * (↑((2 * √T / (√T + √(T - 0))) ^ (2 * M)) : ℂ) *
        deriv (average (trajectory g √T) ν H) 0 =
      principal (g / (4 * √T)) (∫ a, a ∂ν) H := by
  have ha := Real.sqrt_pos.mpr hT
  rw [beta_zero hT M, Complex.ofReal_one, mul_one,
    (average_deriv (mean_integrable hν) (trajectory_deriv g ha) (trajectory_zero g ha) H).deriv]
  ring

end Froissart.SeedForward
