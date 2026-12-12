module

public import Froissart.State
public import Froissart.RateSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-spectral feedback on the fixed trial ball

One profile packs the two terms of the reconstructed transfer jump on the
entire physical half-strip. Differences use a signed auxiliary state with
the same moving support. Positivity of the difference is never required.
The same extension radius and the same buffer are used at both inputs.
-/

@[expose] public section

noncomputable section

open Real Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Profile

variable {q q' : State} {K Λ M : ℝ}

theorem ofTransfer_sub (q q' : State) (y x : ℝ) :
    ofTransfer (q-q') y x = ofTransfer q y x - ofTransfer q' y x :=
  PaperLib.LipschitzSum.sub_apply q q'
    (pair fourth (projIcc 4 (35/2:ℝ) (by norm_num) x) (variableTime y))

theorem coreQuarter_sub (q q' : State) :
    Rate.CoreQuarter (fun y x => ofTransfer q y x - ofTransfer q' y x) ‖q-q'‖ := by
  intro y hy v hv hv' x hx
  dsimp only
  rw [← ofTransfer_sub q q' v x, ← ofTransfer_sub q q' y x]
  exact coreQuarter (q := q-q') le_rfl y hy v hv hv' x hx

/-- The support equations survive subtraction. The sign condition in cone
is used only through the two individual input certificates. -/
theorem auxiliary_sub (hc : q ∈ cone) (hc' : q' ∈ cone) :
    Rate.Auxiliary (fun y x => ofTransfer q y x - ofTransfer q' y x) ‖q-q'‖ := by
  have ha := auxiliary hc le_rfl
  have hb := auxiliary hc' le_rfl
  have hn := norm_nonneg (q-q')
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [ha.zero y hy, hb.zero y hy, sub_zero]
  · intro y hy x hx he
    rw [ha.support y hy x hx he, hb.support y hy x hx he, sub_zero]
  · intro y _ x _
    rw [← ofTransfer_sub, ← Real.norm_eq_abs]
    exact point (q-q') (projIcc 4 (35/2:ℝ) (by norm_num) x) (variableTime y)
  · intro y _ x hx u hu
    rw [← ofTransfer_sub q q' y x, ← ofTransfer_sub q q' y u]
    exact ofTransfer_space (q-q') hx hu y
  exact fun _ hy _ hv hv' _ hx => (coreQuarter_sub q q').relative hn hy hv hv' hx

/-- The radius and buffer disappear from the norm of the difference. -/
theorem spatial_sub (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hK : Rate.MaskBound K) (Λ : ℝ) :
    Rate.Spatial (fun y x => data M Λ q y x - data M Λ q' y x) ((1+K) * ‖q-q'‖) :=
  (auxiliary hc hq).diff_spatial (auxiliary hc' hq') (auxiliary_sub hc hc')
    hK (coreQuarter_sub q q') Λ

theorem stronger_sub (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hK : Rate.MaskBound K) (Λ : ℝ) :
    Rate.LightQuarter (fun y x => data M Λ q y x - data M Λ q' y x) ((1+K) * ‖q-q'‖) :=
  (auxiliary hc hq).diff_energy (auxiliary hc' hq') (auxiliary_sub hc hc')
    hK (coreQuarter_sub q q') Λ

theorem transfer_mem (x : X) : x.val ∈ Icc (4:ℝ) 18 :=
  ⟨x.property.1, x.property.2.trans (by norm_num)⟩

/-- Use the logarithmic coordinate of the trial space, including its endpoint.
The energy estimate is valid for any ratio of positive physical energies. -/
theorem sum_bounds {f : ℝ → ℝ → ℝ} (h : Rate.Spatial f M) (he : Rate.LightQuarter f M)
    (hd : Rate.DelayedRows (Rate.weighted f) (144/7)) :
    Bounds eighth (fun x z => Rate.sumValue f (energy z) x.val) (Rate.sumCost * M) := by
  have htime (x : X) (z w : Time) (hle : energy w ≤ energy z) :
      dist (Rate.sumValue f (energy z) x.val) (Rate.sumValue f (energy w) x.val) ≤
        Rate.sumCost * M * dist z w ^ eighth.val := by
    have hu := h.sum_energy he hd (energy_ge w) hle (transfer_mem x)
    rw [← variableTime_dist (energy_ge w) hle, variableTime_energy, variableTime_energy] at hu
    exact hu
  refine ⟨mul_nonneg Rate.sumCost_nonneg h.nonneg, ?_, ?_, ?_⟩
  · exact fun x z => h.sum_size (energy_ge z) (transfer_mem x)
  · intro x x' z
    rw [Subtype.dist_eq, Real.dist_eq]
    exact h.sum_space hd (energy_ge z) (transfer_mem x) (transfer_mem x')
  · intro x z w
    rcases le_total (energy w) (energy z) with hz|hw
    · exact htime x z w hz
    rw [dist_comm, dist_comm z w]
    exact htime x w z hw

theorem trialJumpBounds (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    Bounds eighth (fun x z => Rate.sumValue (data M Λ q) (energy z) x.val)
      (Rate.sumCost * (Rate.extensionCost K Λ * M)) :=
  sum_bounds (spatial hc hq hK hΛ) (stronger hc hq hK hΛ)
    (Rate.delay_target (ofTransfer q) M Λ)

/-- Total map for a trial operator on State. Only the values on the closed
ball in the supported cone enter the contraction. The other values are zero. -/
def trialJump (M K Λ : ℝ) (q : State) : Input := by
  classical
  exact if h : q ∈ cone ∧ ‖q‖ ≤ M ∧ Rate.MaskBound K ∧ 0 ≤ Λ then
    (trialJumpBounds h.1 h.2.1 h.2.2.1 h.2.2.2).pack
  else 0

def trialJumpCost (K Λ : ℝ) : ℝ := 3 * Rate.sumCost * Rate.extensionCost K Λ

def trialJumpLip (K : ℝ) : ℝ := 3 * Rate.sumCost * (1+K)

theorem trialJumpLip_nonneg (hK : Rate.MaskBound K) : 0 ≤ trialJumpLip K :=
  mul_nonneg (mul_nonneg (by norm_num) Rate.sumCost_nonneg) (by linarith [hK.one])

theorem trialJumpLip_le (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    trialJumpLip K ≤ trialJumpCost K Λ := by
  unfold trialJumpLip trialJumpCost
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) Rate.sumCost_nonneg)
  unfold Rate.extensionCost Rate.baseCost
  linarith [hK.one, mul_nonneg hΛ (zero_le_one.trans hK.one)]

theorem trialJumpCost_nonneg (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    0 ≤ trialJumpCost K Λ :=
  (trialJumpLip_nonneg hK).trans (trialJumpLip_le hK hΛ)

theorem trialJump_eq (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    trialJump M K Λ q = (trialJumpBounds hc hq hK hΛ).pack := by
  classical
  unfold trialJump
  exact dite_eq_left (show q ∈ cone ∧ ‖q‖ ≤ M ∧ Rate.MaskBound K ∧ 0 ≤ Λ from ⟨hc,hq,hK,hΛ⟩)

theorem trialJump_read (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) (x : X) (z : Time) :
    read (trialJump M K Λ q) x z = Rate.sumValue (data M Λ q) (energy z) x.val := by
  rw [trialJump_eq hc hq hK hΛ, Bounds.unpack]

/-- The original transfer jump, also at x = 4 and y = 4. -/
theorem trialJump_lift (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) (x : X) {y : ℝ} (hy : 4 ≤ y) :
    lift (trialJump M K Λ q) x y =
      transferJump (Rate.filteredBanks (rows M Λ q)) x y := by
  rw [lift, trialJump_read hc hq hK hΛ, energy_variableTime hy]
  exact ((spatial hc hq hK hΛ).sum_eq (Rate.delay_target (ofTransfer q) M Λ)
    hy (transfer_mem x)).symm

theorem trialJump_identifies (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    Identifies (trialJump M K Λ q) (Rate.filteredBanks (rows M Λ q)) :=
  fun x _ _ hy => trialJump_lift hc hq hK hΛ x hy.le

theorem trialJump_bound (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    ‖trialJump M K Λ q‖ ≤ trialJumpCost K Λ * M := by
  rw [trialJump_eq hc hq hK hΛ]
  exact (trialJumpBounds hc hq hK hΛ).norm.trans_eq (by unfold trialJumpCost; ring)

/-- Subtract the two original reconstructed rows, then pack their actual
difference. The norm comparison therefore uses the linear part of the
extension and the same choice of logarithmic coordinate at both inputs. -/
theorem trialJump_lip (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    ‖trialJump M K Λ q - trialJump M K Λ q'‖ ≤ trialJumpLip K * ‖q-q'‖ := by
  have h₁ := spatial hc hq hK hΛ
  have h₂ := spatial hc' hq' hK hΛ
  have hΔ := spatial_sub hc hq hc' hq' hK Λ
  have hE := stronger_sub hc hq hc' hq' hK Λ
  have hd : Rate.DelayedRows (Rate.weighted (data M Λ q)) (144/7) :=
    Rate.delay_target (ofTransfer q) M Λ
  have hd' : Rate.DelayedRows (Rate.weighted (data M Λ q')) (144/7) :=
    Rate.delay_target (ofTransfer q') M Λ
  have hb := sum_bounds hΔ hE (Rate.delayed_sub hd hd')
  have he : trialJump M K Λ q - trialJump M K Λ q' = hb.pack := by
    apply read_ext
    intro x z
    change read (trialJump M K Λ q) x z - read (trialJump M K Λ q') x z = read hb.pack x z
    rw [trialJump_read hc hq hK hΛ, trialJump_read hc' hq' hK hΛ, Bounds.unpack]
    exact h₁.sum_sub h₂ hΔ hd hd' (energy_ge z) (transfer_mem x)
  rw [he]
  exact hb.norm.trans_eq (by unfold trialJumpLip; ring)

theorem trialJump_lip_common (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hc' : q' ∈ cone) (hq' : ‖q'‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    ‖trialJump M K Λ q - trialJump M K Λ q'‖ ≤ trialJumpCost K Λ * ‖q-q'‖ :=
  (trialJump_lip hc hq hc' hq' hK hΛ).trans
    (mul_le_mul_of_nonneg_right (trialJumpLip_le hK hΛ) (norm_nonneg _))

end Froissart.Profile
