module

public import Froissart.ScalarInputCore
public import Froissart.State
import Mathlib.Tactic.Ring

/-!
# Restoring the physical jump and adding the single-spectral input

The input space is the one used by the bilinear map. The scalar operator is
fixed independently of the trial state and the coupling.
-/

@[expose] public section

noncomputable section

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Profile

theorem lift_add (F G : Input) (x : X) (y : ℝ) :
    lift (F + G) x y = lift F x y + lift G x y := by
  change (weight x y : ℂ) * (read F x (variableTime y) + read G x (variableTime y)) = _
  rw [lift, lift, mul_add]

theorem lift_smul (c : ℝ) (F : Input) (x : X) (y : ℝ) :
    lift (c • F) x y = (c : ℂ) * lift F x y := by
  change (weight x y : ℂ) * (c • read F x (variableTime y)) =
    (c : ℂ) * ((weight x y : ℂ) * read F x (variableTime y))
  rw [Complex.real_smul, mul_left_comm]

/-- Positivity of the physical weight determines the entire half-strip input. -/
theorem lift_ext {F G : Input} (h : ∀ x : X, ∀ y : ℝ, 4 ≤ y → lift F x y = lift G x y) :
    F = G := by
  apply read_ext
  intro x z
  have he := h x (energy z) (energy_ge z)
  unfold lift at he
  rw [variableTime_energy] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (weight_pos x (energy_ge z)).ne') he

/-- The same multiplier deweights any physical signal cut off above 20. -/
theorem lift_localInverse_mul (F : Input) (x : X) {y : ℝ} (hy : 4 ≤ y)
    (hz : 20 < y → read F x (variableTime y) = 0) :
    lift (localInverse * F) x y = read F x (variableTime y) := by
  change (weight x y : ℂ) * (read localInverse x (variableTime y) *
    read F x (variableTime y)) = _
  rcases le_or_gt y 20 with h|h
  · have hi : (weight x y : ℂ) * read localInverse x (variableTime y) = 1 :=
      localInverse_cancel x hy h
    rw [← mul_assoc,hi,one_mul]
  rw [hz h,mul_zero,mul_zero]

theorem transferJump_add (B D : Trace) (x y : ℝ) :
    transferJump (B + D) x y = transferJump B x y + transferJump D x y := by
  simp only [transferJump,tJump,Pi.add_apply]
  ring

theorem transferJump_smul (c : ℝ) (B : Trace) (x y : ℝ) :
    transferJump (c • B) x y = (c : ℂ) * transferJump B x y := by
  simp only [transferJump,tJump,Pi.smul_apply,Complex.real_smul]
  ring

namespace Identifies

variable {F G : Input} {B D : Trace}

theorem add (hF : Identifies F B) (hG : Identifies G D) :
    Identifies (F + G) (B + D) := by
  intro x hx y hy
  rw [lift_add, hF x hx y hy, hG x hx y hy, transferJump_add]

theorem smul (hF : Identifies F B) (c : ℝ) :
    Identifies (c • F) (c • B) := by
  intro x hx y hy
  rw [lift_smul, hF x hx y hy, transferJump_smul]

end Identifies

end Froissart.Profile

namespace Froissart.ScalarInput

open Scalar.Window

/-- The actual weight and transfer jump of State, including x = 4 and y = 4. -/
theorem lift_U (Z : standard.Data) (x : Profile.X) {y : ℝ} (hy : 4 ≤ y) :
    Profile.lift (U Z) x y = transferJump (standard.trace Z) x y :=
  weighted_U Z x hy

/-- The operator has the true quotient as its value for every time, independent
of how the inverse multiplier was continued past the compact support. -/
theorem read_quotient (Z : standard.Data) (x : Profile.X) (z : Profile.Time) :
    Profile.read (U Z) x z = transferJump (standard.trace Z) x (Profile.energy z) /
      (Profile.weight x (Profile.energy z) : ℂ) := by
  have h := lift_U Z x (Profile.energy_ge z)
  rw [Profile.lift, Profile.variableTime_energy] at h
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr
    (Profile.weight_pos x (Profile.energy_ge z)).ne')).mpr
  exact (mul_comm _ _).trans h

theorem U_unique (V : standard.Data →L[ℝ] Profile.Input)
    (hV : ∀ Z : standard.Data, ∀ x : Profile.X, ∀ y : ℝ, 4 ≤ y →
      Profile.lift (V Z) x y = transferJump (standard.trace Z) x y) :
    V = U := by
  apply ContinuousLinearMap.ext
  intro Z
  exact Profile.lift_ext fun x y hy ↦ (hV Z x y hy).trans (lift_U Z x hy).symm

theorem identifies (Z : standard.Data) : Profile.Identifies (U Z) (standard.trace Z) :=
  fun x _ _ hy ↦ lift_U Z x hy.le

/-- Direct use for the last field of Model.Trial, with the seed and the
filtered reconstruction already identified as a single background. -/
theorem identifies_trial {F : Profile.Input} {B : Trace} {ρ : ℝ → ℝ → ℝ} {ε : ℝ}
    (h : Profile.Identifies F (ε • B + Rate.filteredBanks ρ)) (Z : standard.Data) :
    Profile.Identifies (F + U Z) (ε • B + Model.trace ρ Z) := by
  rw [Model.trace, ← add_assoc]
  exact h.add (identifies Z)

/-- Version taking separate physical identifications for the unscaled seed
and the current double-spectral input. -/
theorem identifies_sum {F G : Profile.Input} {B : Trace} {ρ : ℝ → ℝ → ℝ}
    (hF : Profile.Identifies F B) (hG : Profile.Identifies G (Rate.filteredBanks ρ))
    (ε : ℝ) (Z : standard.Data) :
    Profile.Identifies (ε • F + G + U Z) (ε • B + Model.trace ρ Z) :=
  identifies_trial ((hF.smul ε).add hG) Z

end Froissart.ScalarInput
