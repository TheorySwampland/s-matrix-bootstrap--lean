module

public import Froissart.SeedForward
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


/-! # The original smooth probability window [18,19] -/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedForward

variable {d m L s : ℝ} {u : ℝ → ℝ}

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


end Froissart.SeedForward
