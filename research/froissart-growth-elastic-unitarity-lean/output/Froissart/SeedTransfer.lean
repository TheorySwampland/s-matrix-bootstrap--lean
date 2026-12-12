module

public import Froissart.SeedTransferFit
public import Froissart.SeedWitness
import Mathlib.Tactic.Ring

/-!
# Identification with the jump of the same eight bank values

First remove the fixed weight from each orientation, then sum the
three orientations and take the signed difference of the two transfers.
The final multiplier changes the weight back to the model convention.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedTransfer

open SeedOptical SeedJump MeasureTheory
open Profile (X Time energy)
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem bank_fits (hν : SeedTrajectory.Supported ν) (b : Bank) :
    Fits (fun x z => normalized (banks ν b (point x z)) z) := by
  have he := ((row_fits hν .t .s .u b).add (row_fits hν .u .s .t b)).add
    (row_fits hν .s .t .u b)
  exact he.congr fun x z => by simp only [row,normalized,banks,add_div]

theorem jump_fits (hν : SeedTrajectory.Supported ν) :
    Fits (fun x z => normalized (transferJump (banks ν) x.val (energy z)) z) := by
  obtain ⟨F,hF⟩ := bank_fits hν (bankSigns true true false)
  obtain ⟨G,hG⟩ := bank_fits hν (bankSigns true false false)
  refine ⟨(2*Complex.I)⁻¹ • (F-G),?_⟩
  intro x z
  change (2*Complex.I)⁻¹ * (Profile.read F x z - Profile.read G x z) = _
  rw [hF,hG]
  simp only [normalized,point,transferJump,tJump,div_eq_mul_inv]
  ring

theorem identifies (hν : SeedTrajectory.Supported ν) :
    ∃ F : Profile.Input, Profile.Identifies F (banks ν) := by
  obtain ⟨F,hF⟩ := jump_fits hν
  refine ⟨SeedWeight.factor * F,SeedWeight.identifies F ?_⟩
  intro x _ y hy
  have he := restore (transferJump (banks ν) x.val (energy (Profile.variableTime y)))
    (Profile.variableTime y)
  rw [hF]
  rw [Profile.energy_variableTime hy.le] at he
  dsimp only
  rw [Profile.energy_variableTime hy.le]
  exact he

end Froissart.SeedTransfer

namespace Froissart.SeedWitness

theorem profile : ∃ F : Profile.Input, Profile.Identifies F trace :=
  SeedTransfer.identifies supported

end Froissart.SeedWitness
