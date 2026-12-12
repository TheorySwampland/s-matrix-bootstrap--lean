module

public import Froissart.RateGlobal
public import Froissart.ScalarSubtraction
public import Froissart.ScalarCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The imaginary S wave of a reconstructed trial spectrum

The exact density in the transfer jump is restricted to the scalar window.
Reciprocal-energy regularity of that jump gives measurability in the remaining
integration variable. The weighted spatial estimate retains exponent 1/8
and permits growth y^(3/2). The same construction works for signed
differences, with a norm bound depending on the difference alone.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Model.TrialImag

open Scalar.Window BoundedHolder
open Rate (Spatial weighted filteredBanks DelayedRows)

abbrev Y : ℝ := 144 / 7
abbrev rowPower : ℝ := 3 / 2

variable {f g : ℝ → ℝ → ℝ} {M N L x y : ℝ}

theorem band_mem (s : Scalar.Band standard.H) : s.val ∈ Icc (4 : ℝ) 18 :=
  ⟨s.property.1, s.property.2.trans (by norm_num [standard])⟩

theorem band_le (s : Scalar.Band standard.H) : s.val ≤ Y :=
  (band_mem s).2.trans (by norm_num [Y])

/-- At every light transfer, the original weighted density is recovered
by evaluating the uncompressed jump at positive energy. -/
theorem weighted_continuous (h : Spatial f M) (hx : x ∈ Icc (4 : ℝ) 18) :
    ContinuousOn (fun y : ℝ => weighted f y x) (Ioi 0) := by
  let j := Reconstruction.transferJump (Rate.filteredChart (weighted f)) x
  have hc : Continuous (Reconstruction.compress j) :=
    (h.family.transfer_density x).toRegular.continuous
  have hi : ContinuousOn (fun y : ℝ => y⁻¹) (Ioi 0) :=
    continuousOn_id.inv₀ (fun _ hy => (mem_Ioi.mp hy).ne')
  have hj : ContinuousOn j (Ioi 0) := by
    have hu : ContinuousOn (fun y : ℝ =>
        (y : ℂ) ^ 2 * Reconstruction.compress j y⁻¹) (Ioi 0) :=
      (Complex.continuous_ofReal.pow 2).continuousOn.mul (hc.comp_continuousOn hi)
    exact hu.congr fun y hy => (Reconstruction.compress_inv j (mem_Ioi.mp hy)).symm
  refine ((Complex.continuous_im.comp_continuousOn hj).div_const 2).congr ?_
  intro y hy
  change weighted f y x = (Reconstruction.transferJump (Rate.filteredChart (weighted f)) x y).im / 2
  rw [h.regularRows.light_jump (mem_Ioi.mp hy) hx]
  simp [Complex.mul_im] <;> ring

/-- Evaluation at a fixed energy as a function of the original scalar-band
coordinate. The logarithm from differentiating y^p is absorbed by damping. -/
theorem slice_bounds (h : Spatial f M) (hy : 1 ≤ y) :
    Scalar.Subtraction.Both standard (fun s => weighted f y s.val)
      (M * y ^ rowPower) (3 * M * y ^ rowPower) := by
  constructor
  · intro s
    rw [Real.norm_eq_abs]
    exact h.toDeweighted.weighted_size hy (band_mem s)
  · intro s t
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    exact h.weighted_holder hy (band_mem s) (band_mem t)
      (show standard.μ.val ∈ Icc Rate.chartOrder (1 / 8) by norm_num [standard, Rate.chartOrder])

/-- Only evaluations at y > Y enter the integral. Taking max 1 y keeps
the auxiliary total function defined without any branch in the profile. -/
def slice (h : Spatial f M) (y : ℝ) : standard.Data :=
  ofBounds standard.μ (fun s : Scalar.Band standard.H => weighted f (max 1 y) s.val)
    (C := M * (max 1 y) ^ rowPower) (K := 3 * M * (max 1 y) ^ rowPower)
    (by
      have hm := h.nonneg
      have hy : 0 < max 1 y := zero_lt_one.trans_le (le_max_left _ _)
      positivity)
    (slice_bounds h (le_max_left _ _)).1 (slice_bounds h (le_max_left _ _)).2

theorem slice_value (h : Spatial f M) (hy : 1 ≤ y) (s : Scalar.Band standard.H) :
    value (slice h y) s = weighted f y s.val := by
  change weighted f (max 1 y) s.val = _
  rw [max_eq_right hy]

theorem slice_norm (h : Spatial f M) (hy : 1 ≤ y) :
    ‖slice h y‖ ≤ 4 * M * y ^ rowPower := by
  have hm := h.nonneg
  have hy₀ : 0 < max 1 y := zero_lt_one.trans_le (le_max_left _ _)
  have hs := slice_bounds h (le_max_left (1 : ℝ) y)
  refine (norm_ofBounds_le standard.μ _ (by positivity) (by positivity) hs.1 hs.2).trans_eq ?_
  rw [max_eq_right hy]
  ring

/-- The measured row is an evaluation in the separate energy variable.
No measurability into a nonseparable Hölder space is postulated. -/
theorem rowBound (h : Spatial f M) :
    Scalar.Subtraction.RowBound (D := standard) (slice h) Y rowPower (4 * M) := by
  have hY : 1 ≤ Y := by norm_num [Y]
  refine ⟨hY, by norm_num [rowPower], mul_nonneg (by norm_num) h.nonneg,
    fun y hy => slice_norm h (hY.trans hy.le), ?_⟩
  intro s
  have hc : ContinuousOn (fun y : ℝ => weighted f y s.val) (Ioi Y) :=
    (weighted_continuous h (band_mem s)).mono (Ioi_subset_Ioi (zero_le_one.trans hY))
  have hc' : ContinuousOn (fun y : ℝ => value (slice h y) s) (Ioi Y) :=
    hc.congr (fun y hy => slice_value h (hY.trans (mem_Ioi.mp hy).le) s)
  exact hc'.aestronglyMeasurable measurableSet_Ioi

/-- Coefficient of the original deweighted norm. The two bandwidth factors
are those of the compiled twice-subtracted S projection. -/
def cost : ℝ := 4 * standard.H ^ 2 / Real.pi * (5 / 3 + standard.H / 4) *
  (Y ^ (rowPower - 2) / (2 - rowPower))

theorem cost_pos : 0 < cost := by
  have hH : 0 < standard.H := by norm_num [standard]
  have hY : 0 < Y := by norm_num [Y]
  have hP : 0 < 2 - rowPower := by norm_num [rowPower]
  unfold cost
  positivity

/-- A total candidate for the scalar equation. The chosen witness of a
spatial bound is irrelevant to all values. -/
def data (f : ℝ → ℝ → ℝ) : standard.Data := by
  classical
  exact if h : ∃ M : ℝ, Spatial f M then (rowBound (Classical.choose_spec h)).profile else 0

private theorem profile_congr {σ τ : ℝ → standard.Data}
    (hσ : Scalar.Subtraction.RowBound (D := standard) σ Y rowPower M)
    (hτ : Scalar.Subtraction.RowBound (D := standard) τ Y rowPower N) (he : σ = τ) :
    hσ.profile = hτ.profile := by
  subst τ
  apply PaperLib.LipschitzSum.ext
  intro x
  exact (hσ.profile_value x.val).trans (hτ.profile_value x.val).symm

theorem data_eq (h : Spatial f M) : data f = (rowBound h).profile := by
  classical
  have he : ∃ N : ℝ, Spatial f N := ⟨M, h⟩
  rw [data, dif_pos he]
  apply profile_congr
  funext y
  apply PaperLib.LipschitzSum.ext
  intro x
  rfl

/-- The integral specifying d is independent of all certificates and
uses exactly the y-row occurring in the original bank. -/
theorem data_value (h : Spatial f M) (s : Scalar.Band standard.H) :
    value (data f) s = ∫ y in Ioi Y, weighted f y s.val *
      (Scalar.Subtraction.factor standard s * Scalar.Subtraction.moment (s.val - 4) y) /
        (Real.pi * y ^ 3) := by
  rw [data_eq h, (rowBound h).profile_value]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 1 ≤ y := (by norm_num [Y] : 1 ≤ Y).trans (mem_Ioi.mp hy).le
  rw [Scalar.Subtraction.row, slice_value h hy']

theorem bound (h : Spatial f M) : ‖data f‖ ≤ cost * M := by
  rw [data_eq h]
  exact (rowBound h).profile_norm.trans_eq (by unfold cost; ring)

theorem at_threshold (h : Spatial f M) :
    value (data f) ⟨4, le_rfl, standard.hH⟩ = 0 := by
  rw [data_eq h]
  exact (rowBound h).profile_zero

/-- A positive physical density gives nonnegative scalar data on the closed
band. The formula remains valid at threshold without dividing by the speed. -/
theorem value_nonneg (h : Spatial f M)
    (hp : ∀ y : ℝ, 20 < y → ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ weighted f y x)
    (s : Scalar.Band standard.H) : 0 ≤ value (data f) s := by
  rw [data_value h]
  refine setIntegral_nonneg measurableSet_Ioi (fun y hy => ?_)
  have hy₂ : 20 < y := (by norm_num [Y] : 20 ≤ Y).trans_lt (mem_Ioi.mp hy)
  have hy₀ : 0 < y := by linarith
  have ha := sub_nonneg.mpr s.property.1
  have hfac : 0 ≤ Scalar.Subtraction.factor standard s :=
    mul_nonneg (mul_nonneg (by linarith [s.property.1]) (speed_bounds s.val).1) ha
  have hm : 0 ≤ Scalar.Subtraction.moment (s.val - 4) y :=
    le_trans (by positivity) (Scalar.Subtraction.moment_bounds ha hy₀).1
  exact div_nonneg (mul_nonneg (hp y hy₂ _ (band_mem s)) (mul_nonneg hfac hm)) (by positivity)

/-- The actual imaginary S wave with the phase-space square extracted.
This includes s = 4 and all energies up to 35/2, on the same upper bank. -/
theorem wave (h : Spatial f M) (hd : DelayedRows (weighted f) Y)
    (s : Scalar.Band standard.H) :
    (partialWave (filteredBanks (weighted f)) 0 s.val).im =
      Scalar.phaseSq s.val * value (data f) s := by
  rw [data_eq h]
  refine (rowBound h).im_profile h.analytic.boundary s ?_
  intro t ht
  refine (h.regularRows.compact_absorption h.family hd (band_mem s) (band_le s) ht).trans ?_
  apply congrArg (fun x : ℝ => Real.pi⁻¹ * x)
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 1 ≤ y := (by norm_num [Y] : 1 ≤ Y).trans (mem_Ioi.mp hy).le
  simp only [slice_value h hy', Reconstruction.realKernel, Scalar.Subtraction.kernel]

theorem exists_data (h : Spatial f M) (hd : DelayedRows (weighted f) Y) :
    ∃ d : standard.Data, ‖d‖ ≤ cost * M ∧ value d ⟨4, le_rfl, standard.hH⟩ = 0 ∧
      ∀ s : Scalar.Band standard.H, (partialWave (filteredBanks (weighted f)) 0 s.val).im =
        Scalar.phaseSq s.val * value d s :=
  ⟨data f, bound h, at_threshold h, wave h hd⟩

private theorem profile_sub_eq {σ τ υ : ℝ → standard.Data}
    (hσ : Scalar.Subtraction.RowBound (D := standard) σ Y rowPower M)
    (hτ : Scalar.Subtraction.RowBound (D := standard) τ Y rowPower N)
    (hυ : Scalar.Subtraction.RowBound (D := standard) υ Y rowPower L) (he : σ - τ = υ) :
    hσ.profile - hτ.profile = hυ.profile := by
  subst υ
  exact hσ.profile_sub hτ hυ

/-- The full signed difference is formed before the energy integral. -/
theorem data_sub (hf : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x => f y x - g y x) L) :
    data f - data g = data (fun y x => f y x - g y x) := by
  rw [data_eq hf, data_eq hg, data_eq hΔ]
  apply profile_sub_eq
  funext y
  apply PaperLib.LipschitzSum.ext
  intro x
  change weighted f (max 1 y) x.val.val - weighted g (max 1 y) x.val.val =
    weighted (fun y x => f y x - g y x) (max 1 y) x.val.val
  unfold Rate.weighted Rate.damped
  ring

theorem sub_bound (hf : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x => f y x - g y x) L) :
    ‖data f - data g‖ ≤ cost * L := by
  rw [data_sub hf hg hΔ]
  exact bound hΔ

theorem wave_sub (hf : Spatial f M) (hg : Spatial g N)
    (hdf : DelayedRows (weighted f) Y) (hdg : DelayedRows (weighted g) Y)
    (s : Scalar.Band standard.H) :
    (partialWave (filteredBanks (weighted f) - filteredBanks (weighted g)) 0 s.val).im =
      Scalar.phaseSq s.val * value (data f - data g) s := by
  rw [show filteredBanks (weighted f) - filteredBanks (weighted g) =
      (-1 : ℝ) • filteredBanks (weighted g) + filteredBanks (weighted f) by
        rw [neg_one_smul, add_comm, sub_eq_add_neg],
    partialWave_scale_add hg.analytic.boundary hf.analytic.boundary _ _ s.property.1,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.add_im,
    Complex.neg_im, wave hf hdf, wave hg hdg]
  change -(Scalar.phaseSq s.val * value (data g) s) + Scalar.phaseSq s.val * value (data f) s =
    Scalar.phaseSq s.val * (value (data f) s - value (data g) s)
  ring

/-- The reserve and real-part hypotheses are exactly the two independent
inputs still needed to build the scalar background at a trial state. -/
theorem background {A : Point → ℂ} {B : Bank → Point → ℂ} {ε : ℝ}
    {b e : standard.Data} (ha : HasBankValues A B)
    (hf : Spatial f M) (hd : DelayedRows (weighted f) Y)
    (he : ∀ s : Scalar.Band standard.H, Scalar.phaseSq s.val * value e s =
      ε * (partialWave B 0 s.val).im)
    (hb : ∀ s : Scalar.Band standard.H,
      (partialWave (ε • B + filteredBanks (weighted f)) 0 s.val).re =
        Real.sqrt ((s.val - 4) / s.val) * value b s) :
    standard.Background (ε • B + filteredBanks (weighted f)) b (data f) e := by
  refine ⟨hb, fun s => ?_⟩
  rw [partialWave_scale_add ha hf.analytic.boundary _ _ s.property.1, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, wave hf hd,
    ← he, mul_add]

end Froissart.Model.TrialImag
