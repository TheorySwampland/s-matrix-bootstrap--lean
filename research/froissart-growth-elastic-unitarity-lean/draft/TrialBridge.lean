module

public import Froissart.TrialRealModel
public import Froissart.ScalarInput
public import Froissart.KernelRealization

/-!
# The trial maps from one unscaled seed and one bounded bilinear kernel

The radius, buffer and all seven norm estimates are fixed before the
coupling and the state are chosen. The scalar reserve and both jump inputs
refer to the same seed trace used in the partial waves.
-/

@[expose] public section

noncomputable section

open Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Model

open Scalar.Window Scalar.Coupled BoundedHolder
open Profile (Kernel)

/-- Three actual data of one unscaled seed. The two scalar functions are
in the standard 1/8-Hölder space on the entire closed window. -/
structure SeedRegular (B : Trace) where
  F : Profile.Input
  b : standard.Data
  e : standard.Data
  identifies : Profile.Identifies F B
  real : ∀ s : Scalar.Band standard.H,
    (partialWave B 0 s.val).re = Real.sqrt ((s.val - 4) / s.val) * value b s
  reserve : ∀ s : Scalar.Band standard.H,
    Scalar.phaseSq s.val * value e s = (partialWave B 0 s.val).im

variable {A H : Point → ℂ} {B : Trace} {K c b J ε : ℝ} {Q : Kernel}

namespace SeedRegular

def radius (d : SeedRegular B) : ℝ := 1 + ‖d.F‖

theorem radius_pos (d : SeedRegular B) : 0 < d.radius :=
  add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)

theorem le_radius (d : SeedRegular B) : ‖d.F‖ ≤ d.radius :=
  le_add_of_nonneg_left zero_le_one

/-- The centered real part, the imaginary correction and the jump have
different costs. Only the quadratic size estimates carry the ball coefficient. -/
def envelope (d : SeedRegular B) (Q : Kernel) (J : ℝ) : ℝ :=
  max ‖d.e‖ <|
  max (trialRealCost d.b Q d.radius J) <|
  max (TrialImag.trialCost J (Rate.bufferSize J 0) * ballCoeff Q d.radius) <|
  max (Profile.trialJumpCost J (Rate.bufferSize J 0) * ballCoeff Q d.radius) <|
  max (TrialReal.trialLip J) <|
  max (TrialImag.trialLip J) (Profile.trialJumpLip J)

def cost (d : SeedRegular B) (Q : Kernel) (J : ℝ) : ℝ := max 1 (d.envelope Q J)

theorem cost_pos (d : SeedRegular B) (Q : Kernel) (J : ℝ) : 0 < d.cost Q J :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem reserve_smul (d : SeedRegular B) (ε : ℝ) (s : Scalar.Band standard.H) :
    Scalar.phaseSq s.val * value (ε • d.e) s = ε * (partialWave B 0 s.val).im := by
  change Scalar.phaseSq s.val * (ε * value d.e s) = _
  rw [← d.reserve s, mul_left_comm]

private theorem scaled_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hε : 0 ≤ ε) : ‖ε • x‖ ≤ r * ε := by
  rw [norm_smul, Real.norm_of_nonneg hε, mul_comm ε]
  exact mul_le_mul_of_nonneg_right hx hε

/-- The maps on the ambient space are evaluated only on the same closed
trial region. In particular both inputs to every difference have the same
extension radius and the same buffer. This construction includes ε = 0. -/
def trial (d : SeedRegular B) (Q : Kernel) (hB : HasBankValues A B)
    (hJ : Rate.MaskBound J) (hε : ε ∈ Icc (0 : ℝ) 1) :
    Trial B Q ScalarInput.U d.radius J (d.cost Q J) ε := by
  have hΛ := Rate.bufferSize_nonneg hJ (le_refl 0)
  have hc : d.envelope Q J ≤ d.cost Q J := le_max_right _ _
  simp only [envelope, max_le_iff] at hc
  have he := hc.1
  have hb := hc.2.1
  have hd := hc.2.2.1
  have hf := hc.2.2.2.1
  have hlip := hc.2.2.2.2
  refine {
    e := ε • d.e
    b := trialReal d.b Q d.radius J ε
    d := fun q => TrialImag.data (profile Q d.radius J ε q)
    base := fun q => ε • d.F +
      Profile.trialJump (ballCoeff Q d.radius * ε ^ 2) J (Rate.bufferSize J 0) q
    e_bound := scaled_norm he hε.1
    b_bound := fun _ hq => (trialReal_bound d.b hJ hε hq).trans
      (mul_le_mul_of_nonneg_right hb hε.1)
    d_bound := ?_
    base_bound := ?_
    lip := ?_
    wave := fun _ hq => trialReal_background hB d.real hJ hq (d.reserve_smul ε)
    seed := d.reserve_smul ε
    identifies := ?_ }
  · intro q hq
    have hn := Metric.mem_closedBall_zero_iff.mp hq.2
    exact (TrialImag.trial_bound_scaled (M := ballCoeff Q d.radius) (ε := ε)
      hq.1 hn hJ hΛ).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg ε))
  · intro q hq
    have hn := Metric.mem_closedBall_zero_iff.mp hq.2
    have hj := (Profile.trialJump_bound hq.1 hn hJ hΛ).trans_eq (mul_assoc _ _ _).symm
    exact (norm_add_le _ _).trans (add_le_add (scaled_norm d.le_radius hε.1)
      (hj.trans (mul_le_mul_of_nonneg_right hf (sq_nonneg ε))))
  · intro q hq q' hq'
    have hn := Metric.mem_closedBall_zero_iff.mp hq.2
    have hn' := Metric.mem_closedBall_zero_iff.mp hq'.2
    refine ⟨(trialReal_lip d.b hJ hq hq').trans
      (mul_le_mul_of_nonneg_right hlip.1 (norm_nonneg _)), ?_, ?_⟩
    · exact (TrialImag.trial_lip hq.1 hn hq'.1 hn' hJ hΛ).trans
        (mul_le_mul_of_nonneg_right hlip.2.1 (norm_nonneg _))
    · rw [add_sub_add_left_eq_sub]
      exact (Profile.trialJump_lip hq.1 hn hq'.1 hn' hJ hΛ).trans
        (mul_le_mul_of_nonneg_right hlip.2.2 (norm_nonneg _))
  · intro q hq Z
    exact ScalarInput.identifies_sum d.identifies (Profile.trialJump_identifies hq.1
      (Metric.mem_closedBall_zero_iff.mp hq.2) hJ hΛ) ε Z

end SeedRegular

/-- Conditional reduction to one seed with its actual unscaled data and
the diagonal kernel identity. No trial family or fixed point is an input. -/
theorem exists_of_seed_with_kernel (a : Seed A H B K c b) (d : SeedRegular B)
    (hQ : Profile.Realizes Q) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  obtain ⟨J,hJ⟩ := Rate.exists_maskBound
  refine exists_of_trials (U := ScalarInput.U) a hQ hJ d.radius_pos
    (d.cost_pos Q J) (R₀ := 1) zero_lt_one ?_
  intro ε hε
  exact ⟨d.trial Q a.amplitude.boundary hJ ⟨hε.1.le,hε.2⟩⟩

/-- The bounded physical kernel has an unconditional realization. -/
theorem exists_of_seed (a : Seed A H B K c b) (d : SeedRegular B) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  obtain ⟨Q,hQ⟩ := Froissart.Kernel.exists_realization
  exact exists_of_seed_with_kernel a d hQ

end Froissart.Model
