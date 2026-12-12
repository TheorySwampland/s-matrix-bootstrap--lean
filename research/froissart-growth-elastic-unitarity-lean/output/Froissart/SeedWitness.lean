module

public import Froissart.SeedOpticalLimit
public import Froissart.SeedDirectBoundCore
public import Froissart.SeedEllipseOptical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The explicit optical amplitude and its remaining two estimates

This statement does not assert unitarity for the optical component.
Its conclusion on the final corrected amplitude still requires the
direct high-energy estimate and a transfer profile of the given trace.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedWitness

open SeedSheet SeedTrajectory SeedLog SeedOptical Set MeasureTheory Filter
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open scoped Real Topology

abbrev ν := SeedAverage.ν
abbrev trace := banks ν
def pair (s : ℝ) (t : ℂ) :=
  SeedDirect.direct ν s t + SeedDirect.direct ν s (4 - (s:ℂ) - t)

def plus (s : ℝ) := param true s (√s)
def minus (s : ℝ) := param true s (-(↑(√s):ℂ))
def onset : ℝ := Real.exp 16 + 100

theorem supported : Supported ν := SeedAverage.ae_mem

theorem onset_ge : 19 ≤ onset := by unfold onset; linarith [Real.exp_pos 16]

theorem analytic : Amplitude Model.order (A ν) trace := amplitude supported

theorem delayed : DifferentiableOn ℂ (A ν) (delayedDomain 19) := extension supported

theorem coefficient_value : coefficient ν =
    32 * Real.pi * SeedTrajectory.deriv * (3/2) * (2 / (√21 + √20)) := by
  rw [coefficient_eq,mean,SeedAverage.mean]

theorem positive_limit : 0 < coefficient ν ∧
    Tendsto (fun s => crossSection trace s / (Real.log s)^2) atTop (𝓝 (coefficient ν)) :=
  ⟨coefficient_pos supported,optical_limit supported⟩

variable {s t : ℝ}

theorem square (hs : 0 ≤ s) : (↑(√s):ℂ)^2 = (s:ℂ) := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt hs]

theorem plus_param (hs : 0 ≤ s) : SeedEllipse.Parameter ν (plus s) :=
  parameter supported true (square hs)

theorem minus_param (hs : 0 ≤ s) : SeedEllipse.Parameter ν (minus s) :=
  parameter supported true ((neg_sq _).trans (square hs))

theorem physical_split (hs : 0 < s) (ht : t ∈ Icc (4-s) 0) :
    upperTrace trace s t = pair s t + SeedEllipse.crossed SeedEllipse.plain ν (plus s) (minus s) s t := by
  have ht' : (t:ℂ).re < 19 := by rw [Complex.ofReal_re]; linarith [ht.2]
  have hu : (4-(s:ℂ)-t).re < 19 := by simp; linarith [ht.1]
  have et : L true t = L false t := L_off true (.inl (by linarith))
  have eu : L true (4-(s:ℂ)-t) = L false (4-(s:ℂ)-t) := L_off true (.inl (by linarith))
  simp only [upperTrace,trace,banks,term,H,coordinate,pair,SeedDirect.direct,sub_sub_cancel,
    et,eu,piece_off ν true _ (Or.inl ht'),piece_off ν true _ (Or.inl hu)]
  congr 1
  rw [piece_eq,beta_upper,SeedTrajectory.integral_eq ν true _ (square hs.le)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne')]
  unfold SeedEllipse.crossed SeedEllipse.crossedH plus minus
  ring

def High (M : ℝ) : Prop := ∀ s : ℝ, onset < s → ∀ n : ℕ, Even n →
    0 ≤ (SeedEllipse.wave (pair s) n s).im ∧ (SeedEllipse.wave (pair s) n s).im ≤ M ∧
      |(SeedEllipse.wave (pair s) n s).re| ≤ 100 * (SeedEllipse.wave (pair s) n s).im

theorem comparison {M : ℝ} (hm : 0 ≤ M) (hd : High M) :
    ∃ K D E : ℝ, Background.Comparison trace K D E := by
  refine SeedEllipse.comparison_of_crossed SeedEllipse.plain (UpperExtension.of_same delayed)
    analytic ν onset_ge hm (u := plus) (v := minus) (d := pair) (C := 100) ?_ ?_ ?_ hd
  · intro s hs
    exact plus_param (by linarith [onset_ge])
  · intro s hs
    exact minus_param (by linarith [onset_ge])
  · intro s hs t ht
    exact physical_split (by linarith [onset_ge]) ht

theorem exists_of_direct {M : ℝ} (hm : 0 ≤ M) (hd : High M)
    {F : Profile.Input} (hf : Profile.Identifies F trace) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  obtain ⟨_,_,_,hc⟩ := comparison hm hd
  exact SeedWindow.exists_of_component analytic delayed hc positive_limit.1 positive_limit.2 hf

end Froissart.SeedWitness
