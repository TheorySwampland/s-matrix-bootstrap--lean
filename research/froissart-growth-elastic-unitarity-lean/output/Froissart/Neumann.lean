module

public import ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.Definition
import Mathlib.Tactic.Ring

/-!
# Atlas polynomials and the Neumann normalization

The formula defining the kernel is the right hand side of lean-DLMF
`legendreQ_nat_eq_neumann_integral`. We use the integral itself to avoid importing a
second polynomial hierarchy. The real Heine identification is a separate theorem.
-/

@[expose] public section

noncomputable section

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

/-- Standard integer-degree second-kind kernel off the focal segment. -/
def neumannQ (n : ℕ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, (legendre n t : ℂ) / (z - t)

/-- Parity in the Atlas normalization. -/
theorem legendre_neg (n : ℕ) (z : ℝ) :
    legendre n (-z) = (-1 : ℝ) ^ n * legendre n z := by
  unfold legendre
  rw [Polynomial.shiftedLegendre_eval_symm n ((1 - -z) / 2)]
  rw [show 1 - (1 - -z) / 2 = (1 - z) / 2 by ring]

/-- Reflection across both banks, requiring no choice of square-root branch. -/
theorem neumannQ_neg (n : ℕ) (z : ℂ) :
    neumannQ n (-z) = (-1 : ℂ) ^ (n + 1) * neumannQ n z := by
  have hs := intervalIntegral.integral_comp_neg
    (fun t : ℝ => (legendre n t : ℂ) / (-z - t)) (a := -1) (b := 1)
  simp only [neg_neg] at hs
  unfold neumannQ
  rw [← hs, mul_left_comm ((-1 : ℂ) ^ (n + 1))]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [legendre_neg, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, pow_succ]
  rw [show -z - -(t : ℂ) = -(z - t) by ring, div_neg]
  ring

end Froissart
