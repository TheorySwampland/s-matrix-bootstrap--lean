module

public import Froissart.BoundarySeed
public import Froissart.EllipseExtension
import Mathlib.Tactic.Linarith

/-!
# Continuation of the product background up to its own cut

The same three principal-root functions extend through the artificial
transfer cuts. No continuation across the physical threshold is claimed.
-/

@[expose] public section

noncomputable section

open Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Background

variable {T : ℝ}

/-- The cut in this assertion is the actual cut at T. -/
theorem profile_delayed (hT : 4 ≤ T) :
    DifferentiableOn ℂ (profile T) {z : ℂ | ¬ (z.im = 0 ∧ T ≤ z.re)} := by
  have hslit (z : ℂ) (hz : ¬ (z.im = 0 ∧ T ≤ z.re)) :
      (T : ℂ) - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_ne_zero]
    by_cases hi : z.im = 0
    · exact Or.inl (sub_pos.mpr (lt_of_not_ge fun h => hz ⟨hi,h⟩))
    exact Or.inr hi
  have hs := Complex.differentiableOn_sqrt.comp
    (show DifferentiableOn ℂ (fun z : ℂ => T - z)
      {z : ℂ | ¬ (z.im = 0 ∧ T ≤ z.re)} by fun_prop) (fun z hz => hslit z hz)
  exact (hs.const_add (Real.sqrt T : ℂ)).inv
    (fun z _ => norm_pos_iff.mp (zero_lt_one.trans_le (denom_ge hT false z)))

theorem product_delayed (hT : 4 ≤ T) :
    DifferentiableOn ℂ (channelProduct (profile T)) (delayedDomain T) := by
  have h (j : Channel) :
      DifferentiableOn ℂ (profile T ∘ coordinate j) (delayedDomain T) :=
    (profile_delayed hT).comp (differentiable_coordinate j).differentiableOn
      (fun p hp => hp j)
  exact (((h .s).mul (h .t)).add ((h .t).mul (h .u))).add ((h .u).mul (h .s))

theorem product_extension :
    UpperExtension 17 (channelProduct (profile 17)) (channelProduct (profile 17)) :=
  UpperExtension.of_same (product_delayed (by norm_num))

/-- Combine a more delayed optical term and the background on the common
strip. Agreement with the original sum is checked on the overlap. -/
theorem product_extension_add {A H : Point → ℂ} (hT : 17 ≤ T)
    (g : UpperExtension T A H) (κ : ℝ) :
    UpperExtension 17 (κ • channelProduct (profile 17) + A)
      (κ • channelProduct (profile 17) + H) := by
  have hs : upperStrip 17 ⊆ upperStrip T :=
    fun _ hp => ⟨hp.1,hp.2.1.trans_le hT,hp.2.2.trans_le hT⟩
  have hc : DifferentiableOn ℂ (κ • channelProduct (profile 17)) (upperStrip 17) := by
    rw [show κ • channelProduct (profile 17) =
      fun p => (κ : ℂ) * channelProduct (profile 17) p by funext p; exact Complex.real_smul]
    exact (differentiableOn_const _).mul product_extension.holomorphic
  refine ⟨hc.add (g.holomorphic.mono hs), ?_⟩
  intro p hp h
  rw [Pi.add_apply,Pi.add_apply,g.agree p hp (hs h)]

end Froissart.Background
