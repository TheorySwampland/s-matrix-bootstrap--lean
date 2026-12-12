module

public import Froissart.TrialReal
public import Froissart.TrialImagState
public import Froissart.ModelFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real datum on the same trial region as the imaginary and jump maps

The radius M and buffer Λ are fixed before either state is evaluated.
Only the linear part of the extension survives in the difference. The
coefficient Z of the real seed wave is a separate input.
-/

@[expose] public section

noncomputable section

open Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.TrialReal

open Scalar.Window BoundedHolder
open Profile (State cone)

variable {q q' : State} {M J Λ : ℝ}

/-- Normalized real contribution of the double spectrum on a trial state. -/
def trial (M Λ : ℝ) (q : State) : standard.Data := b (Profile.data M Λ q)

def trialCost (J Λ : ℝ) : ℝ := cost * Rate.extensionCost J Λ

def trialLip (J : ℝ) : ℝ := cost * (1 + J)

theorem trialLip_nonneg (hJ : Rate.MaskBound J) : 0 ≤ trialLip J :=
  mul_nonneg cost_nonneg (by linarith [hJ.one])

theorem trialLip_le (hJ : Rate.MaskBound J) (hΛ : 0 ≤ Λ) :
    trialLip J ≤ trialCost J Λ := by
  apply mul_le_mul_of_nonneg_left _ cost_nonneg
  unfold Rate.extensionCost Rate.baseCost
  linarith [hJ.one, mul_nonneg hΛ (zero_le_one.trans hJ.one)]

theorem trialCost_nonneg (hJ : Rate.MaskBound J) (hΛ : 0 ≤ Λ) :
    0 ≤ trialCost J Λ := (trialLip_nonneg hJ).trans (trialLip_le hJ hΛ)

theorem trial_bound (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (hJ : Rate.MaskBound J) (hΛ : 0 ≤ Λ) :
    ‖trial M Λ q‖ ≤ trialCost J Λ * M := by
  have hd : Rate.DelayedRows (Rate.weighted (Profile.data M Λ q)) (144 / 7) :=
    Rate.delay_target (Profile.ofTransfer q) M Λ
  exact (norm_le (Profile.spatial hc hq hJ hΛ) hd).trans_eq (by unfold trialCost; ring)

/-- No cone membership or positivity of q−q' is required. -/
theorem trial_lip (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hJ : Rate.MaskBound J) (hΛ : 0 ≤ Λ) :
    ‖trial M Λ q - trial M Λ q'‖ ≤ trialLip J * ‖q - q'‖ := by
  have hd (v : State) : Rate.DelayedRows (Rate.weighted (Profile.data M Λ v)) (144 / 7) :=
    Rate.delay_target (Profile.ofTransfer v) M Λ
  exact (sub_norm_le (Profile.spatial hc hq hJ hΛ) (Profile.spatial hc' hq' hJ hΛ)
    (Profile.spatial_sub hc hq hc' hq' hJ Λ) (hd q) (hd q')).trans_eq (by unfold trialLip; ring)

theorem trial_lip_common (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hJ : Rate.MaskBound J) (hΛ : 0 ≤ Λ) :
    ‖trial M Λ q - trial M Λ q'‖ ≤ trialCost J Λ * ‖q - q'‖ :=
  (trial_lip hc hq hc' hq' hJ hΛ).trans
    (mul_le_mul_of_nonneg_right (trialLip_le hJ hΛ) (norm_nonneg _))

theorem trial_wave (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (hJ : Rate.MaskBound J) (hΛ : 0 ≤ Λ)
    (s : WindowBand) :
    (partialWave (Rate.filteredBanks (Profile.rows M Λ q)) 0 s.val).re =
      speed s.val * value (trial M Λ q) s :=
  wave_re (Profile.spatial hc hq hJ hΛ) (Rate.delay_target (Profile.ofTransfer q) M Λ) s

end Froissart.TrialReal

namespace Froissart.Model

open Scalar.Window Scalar.Coupled BoundedHolder
open Profile (State Kernel cone)

variable {Q : Kernel} {q q' : State} {J r ε : ℝ} {A : Point → ℂ} {B : Trace}
  {Z e : standard.Data}

/-- The real b-map for Model.Trial, including the seed at the same coupling. -/
def trialReal (Z : standard.Data) (Q : Kernel) (r J ε : ℝ) (q : State) : standard.Data :=
  ε • Z + TrialReal.b (profile Q r J ε q)

def trialRealSize (Z : standard.Data) (Q : Kernel) (r J : ℝ) : ℝ :=
  ‖Z‖ + TrialReal.cost * coreSize Q r J

/-- The imaginary datum enters the scalar center through the actual operator T. -/
def trialRealCost (Z : standard.Data) (Q : Kernel) (r J : ℝ) : ℝ :=
  trialRealSize Z Q r J +
    ‖standard.T‖ * (TrialImag.trialCost J (Rate.bufferSize J 0) * ballCoeff Q r)

theorem trialRealSize_nonneg (Z : standard.Data) (Q : Kernel) (r : ℝ)
    (hJ : Rate.MaskBound J) : 0 ≤ trialRealSize Z Q r J :=
  add_nonneg (norm_nonneg _) (mul_nonneg TrialReal.cost_nonneg (coreSize_nonneg Q r hJ))

theorem trialRealCost_nonneg (Z : standard.Data) (Q : Kernel) (r : ℝ)
    (hJ : Rate.MaskBound J) : 0 ≤ trialRealCost Z Q r J :=
  add_nonneg (trialRealSize_nonneg Z Q r hJ) (mul_nonneg (norm_nonneg _)
    (mul_nonneg (TrialImag.trialCost_nonneg hJ (Rate.bufferSize_nonneg hJ le_rfl))
      (by unfold ballCoeff; positivity)))

/-- Keep the quadratic coupling factor visible until the final estimate. -/
theorem trialReal_correction (hJ : Rate.MaskBound J) (hq : q ∈ region Q r ε cone) :
    ‖TrialReal.b (profile Q r J ε q)‖ ≤ TrialReal.cost * coreSize Q r J * ε ^ 2 := by
  have hn := Metric.mem_closedBall_zero_iff.mp hq.2
  have hΛ := Rate.bufferSize_nonneg hJ (le_refl 0)
  exact (TrialReal.trial_bound hq.1 hn hJ hΛ).trans_eq
    (by unfold TrialReal.trialCost coreSize; ring)

theorem trialReal_norm (Z : standard.Data) (hJ : Rate.MaskBound J)
    (hε : ε ∈ Icc (0 : ℝ) 1) (hq : q ∈ region Q r ε cone) :
    ‖trialReal Z Q r J ε q‖ ≤ trialRealSize Z Q r J * ε := by
  have hh : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε.1 hε.2
  have hc := (trialReal_correction hJ hq).trans
    (mul_le_mul_of_nonneg_left hh (mul_nonneg TrialReal.cost_nonneg (coreSize_nonneg Q r hJ)))
  rw [trialReal]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl hc).trans_eq ?_)
  rw [norm_smul, Real.norm_of_nonneg hε.1]
  unfold trialRealSize
  ring

/-- Directly usable as the b_bound field after increasing the common L. -/
theorem trialReal_bound (Z : standard.Data) (hJ : Rate.MaskBound J)
    (hε : ε ∈ Icc (0 : ℝ) 1) (hq : q ∈ region Q r ε cone) :
    ‖trialReal Z Q r J ε q - standard.T (TrialImag.data (profile Q r J ε q))‖ ≤
      trialRealCost Z Q r J * ε :=
  TrialImag.center_bound (M := ballCoeff Q r) (ε := ε) hq.1
    (Metric.mem_closedBall_zero_iff.mp hq.2) hJ (Rate.bufferSize_nonneg hJ le_rfl)
    (by unfold ballCoeff; positivity) hε (trialReal_norm Z hJ hε hq)

/-- The common seed profile drops out. No factor from the fixed buffer
occurs in the Lipschitz constant. -/
theorem trialReal_lip (Z : standard.Data) (hJ : Rate.MaskBound J)
    (hq : q ∈ region Q r ε cone) (hq' : q' ∈ region Q r ε cone) :
    ‖trialReal Z Q r J ε q - trialReal Z Q r J ε q'‖ ≤ TrialReal.trialLip J * ‖q - q'‖ := by
  rw [trialReal, trialReal, add_sub_add_left_eq_sub]
  exact TrialReal.trial_lip hq.1 (Metric.mem_closedBall_zero_iff.mp hq.2)
    hq'.1 (Metric.mem_closedBall_zero_iff.mp hq'.2) hJ (Rate.bufferSize_nonneg hJ le_rfl)

theorem trialReal_wave_re (hB : HasBankValues A B)
    (hZ : ∀ s : Scalar.Band standard.H,
      (partialWave B 0 s.val).re = Real.sqrt ((s.val - 4) / s.val) * value Z s)
    (hJ : Rate.MaskBound J) (hq : q ∈ region Q r ε cone) (s : Scalar.Band standard.H) :
    (partialWave (ε • B + Rate.filteredBanks (σ Q r J ε q)) 0 s.val).re =
      Real.sqrt ((s.val - 4) / s.val) * value (trialReal Z Q r J ε q) s := by
  have hn := Metric.mem_closedBall_zero_iff.mp hq.2
  have hΛ := Rate.bufferSize_nonneg hJ (le_refl 0)
  have hf : Rate.Spatial (profile Q r J ε q) (coreSize Q r J * ε ^ 2) := by
    have h := Profile.spatial hq.1 hn hJ hΛ
    rw [← mul_assoc] at h
    exact h
  have hd : Rate.DelayedRows (Rate.weighted (profile Q r J ε q)) (144 / 7) :=
    Rate.delay_target (Profile.ofTransfer q) (ballCoeff Q r * ε ^ 2) (Rate.bufferSize J 0)
  rw [σ, partialWave_scale_add hB hf.analytic.boundary _ _ s.property.1, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hZ s,
    TrialReal.wave_re hf hd s, speed_of_ge s.property.1]
  have he : value (trialReal Z Q r J ε q) s =
      ε * value Z s + value (TrialReal.b (profile Q r J ε q)) s := rfl
  rw [he]
  ring

/-- The real and imaginary maps identify the two projections of exactly
the same trial trace. The seed reserve e is already scaled by ε. -/
theorem trialReal_background (hB : HasBankValues A B)
    (hZ : ∀ s : Scalar.Band standard.H,
      (partialWave B 0 s.val).re = Real.sqrt ((s.val - 4) / s.val) * value Z s)
    (hJ : Rate.MaskBound J) (hq : q ∈ region Q r ε cone)
    (he : ∀ s : Scalar.Band standard.H, Scalar.phaseSq s.val * value e s =
      ε * (partialWave B 0 s.val).im) :
    standard.Background (ε • B + Rate.filteredBanks (σ Q r J ε q))
      (trialReal Z Q r J ε q) (TrialImag.data (profile Q r J ε q)) e :=
  TrialImag.background hB (Profile.spatial hq.1 (Metric.mem_closedBall_zero_iff.mp hq.2)
    hJ (Rate.bufferSize_nonneg hJ le_rfl))
    (Rate.delay_target (Profile.ofTransfer q) (ballCoeff Q r * ε ^ 2) (Rate.bufferSize J 0))
    he (trialReal_wave_re hB hZ hJ hq)

end Froissart.Model
