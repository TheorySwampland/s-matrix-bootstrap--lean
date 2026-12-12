module

public import Froissart.RateCauchy
public import Froissart.BoundaryEnergy
import Mathlib.Tactic.Linarith

/-!
# Specialization of the six-term reconstruction to the filtered light rows

The two transfer estimates on the full charts remain explicit. After they
are supplied, no additional jump identity or absorptive projection formula
is needed for these rows.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy Froissart.Reconstruction
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

def RegularRows (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → ∃ μ M, Regular (light (ρ y)) μ M

def DelayedRows (ρ : ℝ → ℝ → ℝ) (Y : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ Y → ∀ x ∈ Icc (4 : ℝ) 18, ρ y x = 0

abbrev filteredBanks (ρ : ℝ → ℝ → ℝ) : Bank → Point → ℂ :=
  reconstructedBanks (compressedCharts (filteredChart ρ))

variable {ρ : ℝ → ℝ → ℝ} {μ M Y s t x y : ℝ} {e : Bool} {z : ℂ}

theorem RegularRows.continuousOn (h : RegularRows ρ) (hy : 0 < y) :
    ContinuousOn (ρ y) (Icc 4 18) := by
  obtain ⟨_,_,hr⟩ := h y hy
  apply ContinuousOn.congr (Complex.continuous_re.comp hr.continuous).continuousOn
  intro x hx
  simp [light, hx]

theorem RegularRows.delayed (h : RegularRows ρ) (hd : DelayedRows ρ Y) :
    Delayed (filteredChart ρ) Y := by
  intro y hy hY b z _
  obtain ⟨_,_,hr⟩ := h y hy
  exact filteredChart_zero hr (hd y hy hY) b z

theorem RegularRows.compressedProfiles (h : RegularRows ρ) (hz : OutsideLight z)
    (he : OnSide e z) :
    compressedCharts (filteredChart ρ) e z = compress (profile ρ (conformal e z)) := by
  funext r
  by_cases hr : 0 < r
  · simp only [compressedCharts, compress, ite_eq_left hr, filteredChart, profile,
      chartRow_eq (h.continuousOn (inv_pos.mpr hr)) hz he]
  · simp [compressedCharts, compress, hr]

/-- This is precisely the two-region matching predicate in EllipseFilter. -/
theorem RegularRows.compressedRegion (h : RegularRows ρ) (ht : t ≤ 2) :
    ∀ z : ℂ, z.re ≤ t ∨ (z.im = 0 ∧ 2 * c - t ≤ z.re) →
      compressedCharts (filteredChart ρ) (chartSign true z) z =
        compress (profile ρ (conformal (chartSign true z) z)) := by
  intro z hz
  refine h.compressedProfiles ?_ (onSide_chartSign true z)
  intro x hx he
  have he' := congrArg Complex.re (sub_eq_zero.mp he)
  rw [Complex.ofReal_re] at he'
  rcases hz with hl | hr
  · linarith [hx.1]
  · have h' := hr.2
    unfold c at h'
    linarith [hx.2]

theorem RegularRows.compressedOff (h : RegularRows ρ) (hz : ¬ OnCut z) :
    compressedRows (filtered ρ) z = compress (profile ρ (conformal false z)) := by
  funext r
  by_cases hr : 0 < r
  · simp only [compressedRows, compress, ite_eq_left hr,
      filtered_eq_profile (h.continuousOn (inv_pos.mpr hr)) hz]
  · simp [compressedRows, compress, hr]

/-- It suffices to bound the explicit Cauchy chart minus the finite modes.
The transfer and energy Hölder estimates do not initially need to be mixed. -/
theorem RegularRows.family (h : RegularRows ρ)
    (hch : ∀ b z, OnSide b z → TailEstimate (fun y => filteredChart ρ y b z) μ M)
    (hpt : ∀ b (K : Set ℂ), K ⊆ {z | OnSide b z} → IsCompact K →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ K, ∀ t' ∈ K, ∀ y : ℝ, 1 ≤ y →
        dist (filteredChart ρ y b t) (filteredChart ρ y b t') ≤
          L * y ^ (2 - μ) * dist t t' ^ μ) :
    Family (filtered ρ) (filteredChart ρ) (μ / 2) M := by
  refine Family.ofSeparate ?_ ?_ ?_ hch hpt
  · intro y hy
    obtain ⟨_,_,hr⟩ := h y hy
    exact regularRow_holomorphic hr.integral _ _
  · intro y _ z hz
    exact regularRow_hermitian _ hz _ _
  · intro y hy e z _ hz
    obtain ⟨_,_,hr⟩ := h y hy
    exact chartRow_agree hr.integral hz _ _ _

theorem RegularRows.light_jump (h : RegularRows ρ) (hy : 0 < y) (hx : x ∈ Icc (4 : ℝ) 18) :
    Reconstruction.transferJump (filteredChart ρ) x y = (2 * Complex.I) * (ρ y x : ℂ) := by
  obtain ⟨_,_,hr⟩ := h y hy
  exact chartRow_jump hr hx _ _

theorem RegularRows.light_double_jump (h : RegularRows ρ)
    (hf : Family (filtered ρ) (filteredChart ρ) μ M) (hd : DelayedRows ρ Y)
    (hx : x ∈ Icc (4 : ℝ) 18) (hY : x ≤ Y) (hy : 0 < y) (e : Bool) :
    stJump (filteredBanks ρ) e (x, y) = (2 * Complex.I) ^ 2 * (ρ y x : ℂ) :=
  hf.light_double_jump (h.delayed hd) (by linarith [hx.1]) hY hy e (h.light_jump hy hx)

theorem RegularRows.compact_absorption (h : RegularRows ρ)
    (hf : Family (filtered ρ) (filteredChart ρ) μ M) (hd : DelayedRows ρ Y)
    (hs : s ∈ Icc (4 : ℝ) 18) (hsY : s ≤ Y) (ht : t ∈ Icc (4-s) 0) :
    (upperTrace (filteredBanks ρ) s t).im =
      π⁻¹ * ∫ y in Ioi Y, ρ y s * (realKernel y t + realKernel y (4-s-t)) :=
  hf.compact_absorption (h.delayed hd) hs.1 hsY ht ρ
    (fun y hy => h.light_jump (by linarith [hs.1]) hs)

/-- No double discontinuity survives in transfer above 20. Both surviving
first-channel terms evaluate the same real filter on the physical interval. -/
theorem RegularRows.high_row (h : RegularRows ρ)
    (hf : Family (filtered ρ) (filteredChart ρ) μ M) (hs : 20 < s) (ht : t ∈ Icc (4-s) 0) :
    (upperTrace (filteredBanks ρ) s t).im = row (ρ s) (degree s) (fraction s) t +
      row (ρ s) (degree s) (fraction s) (4-s-t) := by
  have hgap (y : ℝ) (hy : 0 < y) : filteredChart ρ y true s = filteredChart ρ y false s := by
    obtain ⟨_,_,hr⟩ := h y hy
    exact chartRow_gap hr hs _ _
  have he := hf.high_absorption (by linarith : 4 ≤ s) ht hgap
  have hr := h.continuousOn (show 0 < s by linarith)
  unfold filtered at he
  rw [regularRow_physical hr ht.2, regularRow_physical hr (by linarith [ht.1] : 4-s-t ≤ 0),
    ← Complex.ofReal_add] at he
  exact Complex.ofReal_injective he

/-- The high absorption theorem supplies the original even-spin projection,
including its kinematic normalization, before adding the separate scalar lift. -/
theorem RegularRows.high_projection (h : RegularRows ρ)
    (hf : Family (filtered ρ) (filteredChart ρ) μ M) (hs : 20 < s) {l : ℕ} (hl : Even l) :
    (partialWave (filteredBanks ρ) l s).im =
      √((s-4)/s) * rowProjection s (ρ s) (degree s) l (fraction s) :=
  partialWave_im_row (by linarith) hl hf.reconstruction.2.2.1.boundary
    (h.continuousOn (by linarith : 0 < s)) (fun _ ht => h.high_row hf hs ht)

end Froissart.Rate
