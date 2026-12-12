module

public import Froissart.EllipseExtension
public import Froissart.BoundarySeed

/-!
# The original domain alone does not provide a delayed extension

This example is a bounded crossing-symmetric analytic block. No elastic
identity or inelastic disk is claimed for it. It separates the analytic
hypotheses needed for continuation of an actual seed.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- A nonzero jump at the artificial t cut excludes agreement on the overlap
with any holomorphic upper extension to threshold 17. -/
theorem original_domain_no_delayed_extension :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), AnalyticBlock 0 A B ∧
      (∀ p, A p = A (p.2, p.1) ∧ A p = A (p.1, coordinate .u p)) ∧
      ∀ G, ¬ UpperExtension 17 A G := by
  let A := channelSum (Background.profile 4)
  let B := channelBanks (Background.chart 4)
  have hb : AnalyticBlock 0 A B := (Background.block (T := 4) le_rfl).channelSumBlock le_rfl
  refine ⟨A, B, hb, channelSum_crossing _, ?_⟩
  intro G hg
  have ht : ((5 : ℝ) : ℂ) ∈ transferStrip 20 17 := by norm_num [transferStrip]
  have he := hg.bank_eq hb.boundary (by norm_num : (4 : ℝ) ≤ 20) ht
    (b := bankSigns true false true) rfl
  have h₁ : Background.chart 4 false ((5 : ℝ) : ℂ) = Background.chart 4 true ((5 : ℝ) : ℂ) :=
    add_left_cancel (add_right_cancel
      (show Background.chart 4 true ((20 : ℝ) : ℂ) + Background.chart 4 false ((5 : ℝ) : ℂ) +
          Background.chart 4 true (4 - ((20 : ℝ) : ℂ) - ((5 : ℝ) : ℂ)) =
        Background.chart 4 true ((20 : ℝ) : ℂ) + Background.chart 4 true ((5 : ℝ) : ℂ) +
          Background.chart 4 true (4 - ((20 : ℝ) : ℂ) - ((5 : ℝ) : ℂ)) from he))
  have hj := Background.chart_jump (T := 4) le_rfl 5
  rw [h₁, sub_self] at hj
  have hn : Real.sqrt ((5 : ℝ) - 4) / 5 ≠ 0 := by norm_num
  exact (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.mpr hn)) hj.symm

end Froissart
