module

public import Froissart.Boundary
public import Froissart.Neumann
import TauCeti.MeasureTheory.Integral.OddSymmetric
import Mathlib.Tactic.Ring

/-! # All odd partial waves vanish on the physical bank -/

@[expose] public section

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

/-- Only the t,u crossing generator and the original bank data are needed. -/
theorem partialWave_odd {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : HasBankValues A B) (hc : ∀ p ∈ domain, A p = A (p.1, coordinate .u p))
    {n : ℕ} (hn : Odd n) {s : ℝ} (hs : 4 ≤ s) : partialWave B n s = 0 := by
  rw [partialWave_rescale B n hs]
  refine mul_eq_zero_of_right _ (intervalIntegral.integral_eq_zero_of_odd ?_ 1)
  refine Filter.Eventually.of_forall fun z => ?_
  rw [legendre_neg, hn.neg_one_pow, neg_one_mul, Complex.ofReal_neg, mul_neg,
    show (s - 4) / 2 * (-z - 1) = 4 - s - ((s - 4) / 2 * (z - 1)) by ring,
    ← upperTrace_crossing h hc hs]

end Froissart
