module

public import Froissart.EllipseCorrection
public import Froissart.RateWeight
public import Froissart.RateReconstruction
public import Froissart.RateFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The upper estimate from a matched physical density

The density on the whole six-term reconstruction is used for the global
analytic block. The explicit filter formula is needed only away from the
supporting cuts, up to the chosen left vertex and on the high real upper lip.
The real energy power in the final estimate is p(τ) − 1 at every spin.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Rate

/-- A single weighted energy family controls the two regions of transfer
that enter the contour estimate. The constant does not depend on z. -/
theorem LightFamily.transferEstimate {σ : ℝ → ℝ → ℝ} {t M : ℝ} {z : ℂ} {e : Bool}
    (h : LightFamily σ (1 - p t) M) (ht : t ∈ Icc 0 2) (he : OnSide e z)
    (hz : z.re ≤ t ∨ 2 * c - t ≤ z.re) :
    Reconstruction.TransferEstimate (profile σ (conformal e z)) (p t) (transferCost M) z := by
  have hw := conformal_root he
  exact ⟨fun _ hy hy' => profile_low h _ hy hy',
    fun _ hy => profile_size h hw ht hz hy,
    fun _ hy _ hv hv' => profile_relative h hw ht hz hy hv hv'⟩

end Rate

namespace Reconstruction

open Rate

/-- Agreement of a regular chart with the explicit interpolated filter.
No identity on a light or heavy cut is part of this comparison. -/
def MatchesFilter (E : Bool → ℂ → ℝ → ℂ) (σ : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ z : ℂ, z.re ≤ t ∨ (z.im = 0 ∧ 2 * c - t ≤ z.re) →
    E (chartSign true z) z = compress (profile σ (conformal (chartSign true z) z))

variable {R : ℂ → ℝ → ℂ} {E : Bool → ℂ → ℝ → ℂ} {μ C : ℝ}
variable {σ f : ℝ → ℝ → ℝ}

/-- The two arcs and the uniform crossed term use the same small root and
the same interpolated degree. The energy threshold only needs to satisfy
the right half-plane inequality. -/
theorem Rows.matched_mass (h : Rows R E μ C) (D : Scalar.Window) (Z : D.Data)
    {s t M L ε : ℝ} (ht : t ∈ Ioc (0 : ℝ) 2) (hs : 2 * c - t ≤ s) (hM : 0 ≤ M)
    (hσ : LightFamily σ (1 - p t) (M * ε ^ 2)) (he : MatchesFilter E σ t)
    (hZ : ‖Z‖ ≤ L * ε ^ 2) :
    contourMass (reconstructedBanks E + D.trace Z) s (ellipseScale s t) ≤
      correctionCost D (1 - p t) (p t) (16 * transferCost M) L *
        ε ^ 2 * Real.log s * s ^ p t := by
  have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1.le, ht.2⟩
  have hp := p_cap ht'
  have hp₀ : 0 < p t := lt_of_lt_of_le (by norm_num [q₀] : 0 < q₀) hp.1
  have hs₀ : 16 ≤ s := by unfold c at hs; linarith [ht.2]
  refine h.correction_mass_of_profile D Z hs₀ ht.1 (by linarith [ht.2]) hp₀ hp.2
    (transferCost_nonneg hM) (fun z hz => ?_) hZ
  have hm : z.re ≤ t ∨ (z.im = 0 ∧ 2 * c - t ≤ z.re) := by
    rcases hz with hz|rfl
    · exact Or.inl hz
    · exact Or.inr ⟨rfl, hs⟩
  refine ⟨profile σ (conformal (chartSign true z) z), he z hm, ?_⟩
  rw [show transferCost M * ε ^ 2 = transferCost (M * ε ^ 2) by unfold transferCost; ring]
  exact hσ.transferEstimate ht' (onSide_chartSign true z) (hm.imp_right And.right)

/-- The constant for the fixed vertex 21/20. The factor nine comes from
the deweighted Hölder estimate in the physical energy variable. -/
def filterMassCost (D : Scalar.Window) (M L : ℝ) : ℝ :=
  correctionCost D (1 - p τ) (p τ) (16 * transferCost (9 * M)) L

theorem filterMassCost_nonneg (D : Scalar.Window) {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) : 0 ≤ filterMassCost D M L :=
  correctionCost_nonneg D _ _
    (mul_nonneg (by norm_num) (transferCost_nonneg (by positivity))) hL

/-- The exact contour-mass hypothesis with one logarithm. -/
theorem Rows.deweighted_mass (h : Rows R E μ C) (D : Scalar.Window) (Z : D.Data)
    {s M L ε : ℝ} (hs : 2 * c - τ ≤ s) (hM : 0 ≤ M)
    (hf : Deweighted f (M * ε ^ 2)) (he : MatchesFilter E (weighted f) τ)
    (hZ : ‖Z‖ ≤ L * ε ^ 2) :
    contourMass (reconstructedBanks E + D.trace Z) s (ellipseScale s τ) ≤
      filterMassCost D M L * ε ^ 2 * Real.log s * s ^ p τ := by
  have hσ := hf.lightFamily τ_mem
  rw [← mul_assoc] at hσ
  exact h.matched_mass D Z ⟨by norm_num [τ], τ_mem.2⟩ hs
    (by positivity : 0 ≤ 9 * M) hσ he hZ

/-- Explicit all-spin upper estimate in the form used by Rate.uniform_row. -/
theorem Rows.deweighted_wave (h : Rows R E μ C) (D : Scalar.Window) (Z : D.Data)
    {s M L ε : ℝ} (hs : 2 * c - τ ≤ s) (hM : 0 ≤ M)
    (hf : Deweighted f (M * ε ^ 2)) (he : MatchesFilter E (weighted f) τ)
    (hZ : ‖Z‖ ≤ L * ε ^ 2) (n : ℕ) :
    ‖partialWave (reconstructedBanks E + D.trace Z) n s‖ ≤ 2 * filterMassCost D M L *
      ε ^ 2 * Real.log s ^ (2 : ℝ) * s ^ (p τ - 1) * Real.exp (-(n : ℝ) * α s τ) := by
  have hs₀ : 16 ≤ s := (by norm_num [c, τ] : 16 ≤ 2 * c - τ).trans hs
  have hsum := h.reconstruct.add
    ((D.analyticBlock Z).mono (show 0 ≤ 2 - μ by linarith [h.lt_one]))
  have hm : contourMass (reconstructedBanks E + D.trace Z) s (ellipseScale s τ) ≤
      filterMassCost D M L * ε ^ 2 * Real.log s ^ (1 : ℝ) * s ^ p τ := by
    rw [Real.rpow_one]
    exact h.deweighted_mass D Z hs hM hf he hZ
  have hu := partialWave_le_of_mass hsum.boundary hsum.holomorphic hs₀
    (by norm_num [τ] : 1 ≤ τ) (by norm_num [τ]) hm n
  simpa only [one_add_one_eq_two, α] using hu

/-!
## The explicit filtered charts

The equalities at both ends come from the Cauchy representation of the
same row family. This form does not require a separate matching hypothesis.
-/

theorem Family.filtered_mass
    (h : Family (filtered (weighted f)) (filteredChart (weighted f)) μ C)
    (hr : RegularRows (weighted f)) (D : Scalar.Window) (Z : D.Data)
    {s M L ε : ℝ} (hs : 2 * c - τ ≤ s) (hM : 0 ≤ M)
    (hf : Deweighted f (M * ε ^ 2)) (hZ : ‖Z‖ ≤ L * ε ^ 2) :
    contourMass (filteredBanks (weighted f) + D.trace Z) s (ellipseScale s τ) ≤
      filterMassCost D M L * ε ^ 2 * Real.log s * s ^ p τ :=
  h.rows.deweighted_mass D Z hs hM hf (hr.compressedRegion τ_mem.2) hZ

theorem Family.filtered_wave
    (h : Family (filtered (weighted f)) (filteredChart (weighted f)) μ C)
    (hr : RegularRows (weighted f)) (D : Scalar.Window) (Z : D.Data)
    {s M L ε : ℝ} (hs : 2 * c - τ ≤ s) (hM : 0 ≤ M)
    (hf : Deweighted f (M * ε ^ 2)) (hZ : ‖Z‖ ≤ L * ε ^ 2) (n : ℕ) :
    ‖partialWave (filteredBanks (weighted f) + D.trace Z) n s‖ ≤ 2 * filterMassCost D M L *
      ε ^ 2 * Real.log s ^ (2 : ℝ) * s ^ (p τ - 1) * Real.exp (-(n : ℝ) * α s τ) :=
  h.rows.deweighted_wave D Z hs hM hf (hr.compressedRegion τ_mem.2) hZ n

theorem Family.filtered_compact {ρ : ℝ → ℝ → ℝ}
    (h : Family (filtered ρ) (filteredChart ρ) μ C) (D : Scalar.Window) (Z : D.Data)
    {s S t K L ε : ℝ} (hs : 4 < s) (hS : s ≤ S) (ht : 0 < t) (hcut : t < 4)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : C ≤ K * ε ^ 2) (hZ : ‖Z‖ ≤ L * ε ^ 2) (n : ℕ) :
    ‖partialWave (filteredBanks ρ + D.trace Z) n s‖ ≤
      (6 * compactMaximum D μ (4 * K) L S * S / t) * ε ^ 2 * Real.exp (-(n : ℝ) * α s t) :=
  h.rows.correction_compact D Z hs hS ht hcut (by positivity : 0 ≤ 4 * K)
    hL (by linarith only [hC]) hZ n

end Reconstruction

end Froissart
