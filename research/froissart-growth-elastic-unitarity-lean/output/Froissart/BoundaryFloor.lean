module

public import Froissart.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform threshold reserve from a positive seed

In the compact-energy argument the chosen light interval must be independent of the
final coupling. The constants below depend only on the seed trace and the coefficient
of the quadratic remainder. No limit or differentiability hypothesis on a family of
partial waves is required.
-/

@[expose] public section

namespace Froissart

open Set MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

/-- Uniform positivity over a shrinking triangular strip from a single positive value. -/
theorem exists_upperTrace_re_floor (h : HasBankValues A B)
    (h₀ : 0 < (upperTrace B 4 0).re) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Icc 4 (4 + δ), ∀ t ∈ Icc (4 - s) 0,
      (upperTrace B 4 0).re / 2 ≤ (upperTrace B s t).re := by
  have hc := (Complex.continuous_re.comp_continuousOn (continuousOn_upperTrace h))
    (4, 0) (show (4 : ℝ) ≤ 4 from le_rfl)
  obtain ⟨r, hr, hnear⟩ := Metric.continuousWithinAt_iff.mp hc
    ((upperTrace B 4 0).re / 2) (by positivity)
  refine ⟨min 1 (r / 2), by positivity, min_le_left _ _, ?_⟩
  intro s hs t ht
  have hδ := min_le_right (1 : ℝ) (r / 2)
  have hd : dist (s, t) ((4 : ℝ), (0 : ℝ)) < r := by
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hv : |(upperTrace B s t).re - (upperTrace B 4 0).re| <
      (upperTrace B 4 0).re / 2 := by
    simpa only [Function.comp_apply, Real.dist_eq] using hnear (x := (s, t)) hs.1 hd
  linarith only [(abs_lt.mp hv).1]

/-- Apply a real lower bound pointwise in transfer and integrate the actual S wave. -/
theorem sWave_re_lower (h : HasBankValues A B) {s m : ℝ} (hs : 4 ≤ s)
    (hm : ∀ t ∈ Icc (4 - s) 0, m ≤ (upperTrace B s t).re) :
    Real.sqrt ((s - 4) / s) * m / 2 ≤ (partialWave B 0 s).re := by
  let f : ℝ → ℂ := fun z ↦ upperTrace B s ((s - 4) / 2 * (z - 1))
  have hf : Continuous f := (continuous_upperTrace h hs).comp
    (show Continuous (fun z : ℝ ↦ (s - 4) / 2 * (z - 1)) by fun_prop)
  have hlo : (∫ _ in (-1 : ℝ)..1, m) ≤ ∫ z in (-1 : ℝ)..1, (f z).re := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (Complex.continuous_re.comp hf |>.intervalIntegrable _ _) ?_
    intro z hz
    apply hm
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hz.1)]
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hz.2)
  have heq : (∫ z in (-1 : ℝ)..1, (f z).re) = (∫ z in (-1 : ℝ)..1, f z).re :=
    intervalIntegral.intervalIntegral_re (hf.intervalIntegrable _ _)
  rw [heq, intervalIntegral.integral_const, smul_eq_mul] at hlo
  have hp (z : ℝ) : legendre 0 z = 1 := by simp [legendre, Polynomial.shiftedLegendre]
  rw [partialWave_rescale B 0 hs]
  simp_rw [hp, Complex.ofReal_one, mul_one]
  change _ ≤ ((↑(Real.sqrt ((s - 4) / s) / 4) : ℂ) * ∫ z in (-1 : ℝ)..1, f z).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg ((s - 4) / s))]

private theorem phaseSpace_lower {s : ℝ} (hs : s ∈ Icc (4 : ℝ) 5) :
    Real.sqrt (s - 4) / 3 ≤ Real.sqrt ((s - 4) / s) := by
  have hs₀ : 0 < s := by linarith [hs.1]
  rw [Real.sqrt_div (sub_nonneg.mpr hs.1)]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hs.2]⟩)

/-- The interval, reserve and permissible coupling can be fixed before choosing
the completed amplitude. The quadratic remainder is needed on the physical strip
at the energy being estimated only. -/
theorem exists_uniform_sWave_re_floor {S : Point → ℂ} {T : Bank → Point → ℂ}
    (hseed : HasBankValues S T) (h₀ : 0 < (upperTrace T 4 0).re)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ ε₀ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ε₀ ∧ 0 < c ∧
      ∀ ε ∈ Ioc 0 ε₀, ∀ s ∈ Icc 4 (4 + δ),
      ∀ {A : Point → ℂ} {B : Bank → Point → ℂ}, HasBankValues A B →
      (∀ t ∈ Icc (4 - s) 0, ‖upperTrace B s t - ε * upperTrace T s t‖ ≤ M * ε ^ 2) →
      c * ε * Real.sqrt (s - 4) ≤ (partialWave B 0 s).re := by
  obtain ⟨δ, hδ, hδ', hT⟩ := exists_upperTrace_re_floor hseed h₀
  set a := (upperTrace T 4 0).re
  refine ⟨δ, a / 4 / (M + 1), a / 24, hδ, hδ', by positivity, by positivity, ?_⟩
  intro ε hε s hs A B h hrem
  have hε₀ : 0 ≤ ε := hε.1.le
  have hμε : M * ε ≤ a / 4 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < M + 1)).mp hε.2, hε₀]
  have hB (t : ℝ) (ht : t ∈ Icc (4 - s) 0) :
      a / 4 * ε ≤ (upperTrace B s t).re := by
    have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hrem t ht))).1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hr
    linarith only [hr, mul_le_mul_of_nonneg_right hμε hε₀,
      mul_le_mul_of_nonneg_left (hT s hs t ht) hε₀]
  have hβ := phaseSpace_lower (s := s) ⟨hs.1, by linarith [hs.2]⟩
  refine le_trans ?_ (sWave_re_lower h hs.1 hB)
  linarith only [mul_le_mul_of_nonneg_right hβ
    (show 0 ≤ a / 4 * ε by positivity)]

/-- Elasticity converts the reserve into an absorptive floor. The second bound
absorbs the phase-space denominator appearing in the forward reconstruction. -/
theorem sWave_floor_of_elastic {s c ε : ℝ} (hs : 4 < s) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hreal : c * ε * Real.sqrt (s - 4) ≤ (partialWave B 0 s).re)
    (hel : (partialWave B 0 s).im = ‖partialWave B 0 s‖ ^ 2) :
    c ^ 2 * ε ^ 2 * (s - 4) ≤ (partialWave B 0 s).im ∧
    2 * c ^ 2 * ε ^ 2 * Real.sqrt (s - 4) ≤
      2 / Real.sqrt ((s - 4) / s) * (partialWave B 0 s).im := by
  have hs₄ : 0 < s - 4 := sub_pos.mpr hs
  have hs₀ : 0 < s := by linarith
  have hsq : c ^ 2 * ε ^ 2 * (s - 4) ≤ (partialWave B 0 s).im := by
    have hh := pow_le_pow_left₀ (by positivity) (hreal.trans (Complex.re_le_norm _)) 2
    simpa only [hel, mul_pow, Real.sq_sqrt hs₄.le] using hh
  refine ⟨hsq, ?_⟩
  have hβ : Real.sqrt ((s - 4) / s) ≤ Real.sqrt (s - 4) :=
    Real.sqrt_le_sqrt (div_le_self hs₄.le (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.sqrt ((s - 4) / s))]
  calc
    _ ≤ 2 * c ^ 2 * ε ^ 2 * Real.sqrt (s - 4) * Real.sqrt (s - 4) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    _ = 2 * (c ^ 2 * ε ^ 2 * (s - 4)) := by
      rw [mul_assoc _ (Real.sqrt (s - 4)), ← sq, Real.sq_sqrt hs₄.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by norm_num)

end Froissart
