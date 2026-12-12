module

public import Froissart.TrialImag
public import Froissart.TrialJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized imaginary background on a ball of trial states

Both states use the same radius M and buffer Λ. The fixed buffer therefore
disappears from the difference estimate. All certificates concern the actual
filtered banks before the scalar lift is added.
-/

@[expose] public section

noncomputable section

open Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Model.TrialImag

open Scalar.Window BoundedHolder
open Profile (State cone)

variable {q q' : State} {M K Λ ε : ℝ}

/-- The total d-map on the ambient Banach space. The estimates apply to
its restriction to the supported cone intersected with the closed ball. -/
def trial (M Λ : ℝ) (q : State) : standard.Data :=
  data (Profile.data M Λ q)

def trialCost (K Λ : ℝ) : ℝ := cost * Rate.extensionCost K Λ

def trialLip (K : ℝ) : ℝ := cost * (1 + K)

theorem trialLip_nonneg (hK : Rate.MaskBound K) : 0 ≤ trialLip K :=
  mul_nonneg cost_pos.le (by linarith [hK.one])

theorem trialLip_le (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    trialLip K ≤ trialCost K Λ := by
  apply mul_le_mul_of_nonneg_left _ cost_pos.le
  unfold Rate.extensionCost Rate.baseCost
  linarith [hK.one, mul_nonneg hΛ (zero_le_one.trans hK.one)]

theorem trialCost_nonneg (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) : 0 ≤ trialCost K Λ :=
  (trialLip_nonneg hK).trans (trialLip_le hK hΛ)

theorem trial_bound (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    ‖trial M Λ q‖ ≤ trialCost K Λ * M :=
  (bound (Profile.spatial hc hq hK hΛ)).trans_eq (by unfold trialCost; ring)

theorem trial_bound_scaled (hc : q ∈ cone) (hq : ‖q‖ ≤ M * ε ^ 2)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    ‖trial (M * ε ^ 2) Λ q‖ ≤ trialCost K Λ * M * ε ^ 2 :=
  (trial_bound hc hq hK hΛ).trans_eq (mul_assoc _ _ _).symm

theorem trial_zero (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    value (trial M Λ q) ⟨4, le_rfl, standard.hH⟩ = 0 :=
  at_threshold (Profile.spatial hc hq hK hΛ)

theorem trial_nonneg (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) (s : Scalar.Band standard.H) :
    0 ≤ value (trial M Λ q) s :=
  value_nonneg (Profile.spatial hc hq hK hΛ) (Profile.reconstruct hc hq hK hΛ).positive s

/-- No support or positivity property of the signed difference is needed
beyond the estimates obtained from the two states themselves. -/
theorem trial_lip (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    ‖trial M Λ q - trial M Λ q'‖ ≤ trialLip K * ‖q - q'‖ :=
  (sub_bound (Profile.spatial hc hq hK hΛ) (Profile.spatial hc' hq' hK hΛ)
    (Profile.spatial_sub hc hq hc' hq' hK Λ)).trans_eq (by unfold trialLip; ring)

theorem trial_lip_common (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    ‖trial M Λ q - trial M Λ q'‖ ≤ trialCost K Λ * ‖q - q'‖ :=
  (trial_lip hc hq hc' hq' hK hΛ).trans
    (mul_le_mul_of_nonneg_right (trialLip_le hK hΛ) (norm_nonneg _))

theorem trial_wave (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ)
    (s : Scalar.Band standard.H) :
    (partialWave (Rate.filteredBanks (Profile.rows M Λ q)) 0 s.val).im =
      Scalar.phaseSq s.val * value (trial M Λ q) s :=
  wave (Profile.spatial hc hq hK hΛ) (Rate.delay_target _ _ _) s

theorem trial_wave_sub (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ)
    (s : Scalar.Band standard.H) :
    (partialWave (Rate.filteredBanks (Profile.rows M Λ q) -
      Rate.filteredBanks (Profile.rows M Λ q')) 0 s.val).im =
      Scalar.phaseSq s.val * value (trial M Λ q - trial M Λ q') s :=
  wave_sub (Profile.spatial hc hq hK hΛ) (Profile.spatial hc' hq' hK hΛ)
    (Rate.delay_target _ _ _) (Rate.delay_target _ _ _) s

/-- The seed reserve and the real part are supplied by the other two
scalar profiles. No separate imaginary-part identification is needed. -/
theorem trial_background {A : Point → ℂ} {B : Bank → Point → ℂ} {b e : standard.Data}
    (ha : HasBankValues A B) (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ)
    (he : ∀ s : Scalar.Band standard.H, Scalar.phaseSq s.val * value e s =
      ε * (partialWave B 0 s.val).im)
    (hb : ∀ s : Scalar.Band standard.H,
      (partialWave (ε • B + Rate.filteredBanks (Profile.rows M Λ q)) 0 s.val).re =
        Real.sqrt ((s.val - 4) / s.val) * value b s) :
    standard.Background (ε • B + Rate.filteredBanks (Profile.rows M Λ q)) b (trial M Λ q) e :=
  background ha (Profile.spatial hc hq hK hΛ) (Rate.delay_target _ _ _) he hb

/-- Bound the real center b−T d required by the scalar contraction.
The coefficient is independent of the coupling on 0 ≤ ε ≤ 1. -/
theorem center_bound {b : standard.Data} {L : ℝ}
    (hc : q ∈ cone) (hq : ‖q‖ ≤ M * ε ^ 2) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ)
    (hM : 0 ≤ M) (hε : ε ∈ Icc (0 : ℝ) 1) (hb : ‖b‖ ≤ L * ε) :
    ‖b - standard.T (trial (M * ε ^ 2) Λ q)‖ ≤
      (L + ‖standard.T‖ * (trialCost K Λ * M)) * ε := by
  have hε' : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
  have hdt := (trial_bound_scaled hc hq hK hΛ).trans
    (mul_le_mul_of_nonneg_left hε' (mul_nonneg (trialCost_nonneg hK hΛ) hM))
  have ht := (standard.T.le_opNorm (trial (M * ε ^ 2) Λ q)).trans
    (mul_le_mul_of_nonneg_left hdt (norm_nonneg standard.T))
  exact (norm_sub_le _ _).trans ((add_le_add hb ht).trans_eq (by ring))

/-- The same state norm controls the center's variation. -/
theorem center_lip {b b' : standard.Data} {L : ℝ}
    (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) (hb : ‖b - b'‖ ≤ L * ‖q - q'‖) :
    ‖(b - standard.T (trial M Λ q)) - (b' - standard.T (trial M Λ q'))‖ ≤
      (L + ‖standard.T‖ * trialLip K) * ‖q - q'‖ := by
  have hd := trial_lip hc hq hc' hq' hK hΛ
  have ht := (standard.T.le_opNorm (trial M Λ q - trial M Λ q')).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg standard.T))
  rw [sub_sub_sub_comm, ← map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hb ht).trans_eq (by ring))

end Froissart.Model.TrialImag
