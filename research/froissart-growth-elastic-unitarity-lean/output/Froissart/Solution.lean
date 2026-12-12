module

public import Froissart.SeedTransfer
public import Froissart.SeedHigh

@[expose] public section

namespace ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Atlas 61: an exactly elastic low-energy amplitude with two-sided logarithmic-squared
cross-section growth at every sufficiently large real energy. -/
theorem exists_froissart_amplitude :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  obtain ⟨M, hm, hd⟩ := Froissart.SeedWitness.high
  obtain ⟨F, hf⟩ := Froissart.SeedWitness.profile
  exact Froissart.SeedWitness.exists_of_direct hm hd hf

end ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
