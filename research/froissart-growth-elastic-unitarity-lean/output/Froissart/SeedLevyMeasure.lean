module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive measures for powers of the exponential square-root trajectory

A common change of variables r = 1/(4x²) is used for every index n ≥ 1.
Comparing densities on the same half-line therefore gives measure order,
including the explicit (n+m)/n factor. The bound on the first moment uses
only an ordinary Gaussian majorant.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped ENNReal

namespace Froissart.SeedLevy

def radius (x : ℝ) := (4 * x ^ 2)⁻¹

def normalizer (n : ℕ) : ℝ := 2 * (n:ℝ) / Real.sqrt Real.pi

def density (a : ℝ) (n : ℕ) (x : ℝ) :=
  normalizer n * Real.exp (-(n:ℝ)^2 * x^2 - a * radius x)

def positiveDensity (a : ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (density a n x)

def source (a : ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (positiveDensity a n)

/-- This definition is used at positive indices. Index zero would need
a separate Dirac mass to represent the zeroth power. -/
def μ (a : ℝ) (n : ℕ) : Measure ℝ := (source a n).map radius

variable {a : ℝ} {n m : ℕ}

theorem radius_nonneg (x : ℝ) : 0 ≤ radius x := by unfold radius; positivity

theorem radius_pos {x : ℝ} (hx : 0 < x) : 0 < radius x := by unfold radius; positivity

theorem radius_measurable : Measurable radius := by unfold radius; fun_prop

theorem normalizer_nonneg (n : ℕ) : 0 ≤ normalizer n := by unfold normalizer; positivity

theorem density_nonneg (a : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ density a n x :=
  mul_nonneg (normalizer_nonneg n) (Real.exp_pos _).le

theorem density_measurable (a : ℝ) (n : ℕ) : Measurable (density a n) := by
  unfold density radius
  fun_prop

theorem positiveDensity_measurable (a : ℝ) (n : ℕ) : Measurable (positiveDensity a n) :=
  ENNReal.measurable_ofReal.comp (density_measurable a n)

theorem positiveDensity_lt_top (a : ℝ) (n : ℕ) (x : ℝ) : positiveDensity a n x < ⊤ :=
  ENNReal.ofReal_lt_top

theorem positiveDensity_toReal (a : ℝ) (n : ℕ) (x : ℝ) :
    (positiveDensity a n x).toReal = density a n x :=
  ENNReal.toReal_ofReal (density_nonneg a n x)

theorem ae_pos (a : ℝ) (n : ℕ) : ∀ᵐ r ∂μ a n, 0 < r := by
  unfold μ
  rw [ae_map_iff radius_measurable.aemeasurable measurableSet_Ioi]
  unfold source
  rw [ae_withDensity_iff (positiveDensity_measurable a n)]
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hx _ ↦ radius_pos hx

theorem restrict_Ioi (a : ℝ) (n : ℕ) : (μ a n).restrict (Ioi 0) = μ a n :=
  Measure.restrict_eq_self_of_ae_mem (ae_pos a n)

theorem restrict_Ici (a : ℝ) (n : ℕ) : (μ a n).restrict (Ici 0) = μ a n :=
  Measure.restrict_eq_self_of_ae_mem ((ae_pos a n).mono fun _ hr ↦ hr.le)

section Pushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Change variables for ordinary and complex integrability. -/
theorem integrable_iff (a : ℝ) (n : ℕ) {f : ℝ → E} (hf : Continuous f) :
    Integrable f (μ a n) ↔ IntegrableOn (fun x ↦ density a n x • f (radius x)) (Ioi 0) := by
  unfold μ IntegrableOn
  rw [integrable_map_measure hf.aestronglyMeasurable radius_measurable.aemeasurable]
  unfold source
  rw [integrable_withDensity_iff_integrable_smul' (positiveDensity_measurable a n)
    (Eventually.of_forall (positiveDensity_lt_top a n))]
  simp only [Function.comp_apply,positiveDensity_toReal]

theorem integral_eq (a : ℝ) (n : ℕ) {f : ℝ → E} (hf : Continuous f) :
    (∫ r, f r ∂μ a n) = ∫ x in Ioi (0:ℝ), density a n x • f (radius x) := by
  unfold μ
  rw [integral_map radius_measurable.aemeasurable hf.aestronglyMeasurable]
  unfold source
  rw [integral_withDensity_eq_integral_toReal_smul (positiveDensity_measurable a n)
    (Eventually.of_forall (positiveDensity_lt_top a n))]
  simp only [positiveDensity_toReal]

end Pushforward

private theorem index_pos (hn : 1 ≤ n) : 0 < (n:ℝ) :=
  Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)

theorem density_integrable (ha : 0 ≤ a) (hn : 1 ≤ n) :
    Integrable (density a n) := by
  have h := (integrable_exp_neg_mul_sq (sq_pos_of_pos (index_pos hn))).const_mul (normalizer n)
  refine h.mono' (density_measurable a n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (density_nonneg _ _ _),density]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg ha (radius_nonneg x)))) (normalizer_nonneg n)

theorem finite (ha : 0 ≤ a) (hn : 1 ≤ n) : IsFiniteMeasure (μ a n) := by
  apply (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).mp
  apply (integrable_iff a n (f := fun _ ↦ (1:ℝ)) continuous_const).mpr
  simpa only [smul_eq_mul,mul_one] using
    (density_integrable ha hn).integrableOn (s := Ioi (0:ℝ))

private theorem radius_exp_le (ha : 0 < a) (x : ℝ) :
    radius x * Real.exp (-(a * radius x)) ≤ a⁻¹ := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    inv_mul_eq_div,le_div_iff₀ ha]
  linarith only [Real.add_one_le_exp (a * radius x)]

theorem density_moment_le (ha : 0 < a) (n : ℕ) (x : ℝ) :
    density a n x * radius x ≤
      (normalizer n * a⁻¹) * Real.exp (-(n:ℝ)^2 * x^2) := by
  rw [density,sub_eq_add_neg,Real.exp_add]
  calc
    _ = normalizer n * Real.exp (-(n:ℝ)^2*x^2) *
        (radius x * Real.exp (-(a * radius x))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (radius_exp_le ha x)
      (mul_nonneg (normalizer_nonneg n) (Real.exp_pos _).le)).trans_eq (by ring)

/-- Finiteness of the first moment holds without using the transform identity. -/
theorem integrable_radius (ha : 0 < a) (hn : 1 ≤ n) :
    Integrable (fun r : ℝ ↦ r) (μ a n) := by
  apply (integrable_iff a n (f := fun r : ℝ ↦ r) continuous_id').mpr
  simp only [smul_eq_mul]
  have h := (integrable_exp_neg_mul_sq (sq_pos_of_pos (index_pos hn))).const_mul
    (normalizer n * a⁻¹)
  have hm : Measurable (fun x ↦ density a n x * radius x) :=
    (density_measurable a n).mul radius_measurable
  refine (h.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)).integrableOn
  rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg a n x) (radius_nonneg x))]
  exact density_moment_le ha n x

/-- Upper bounds on the measures come directly from their common base measure. -/
theorem density_le (a : ℝ) (hn : 1 ≤ n) (hm : n ≤ m) (x : ℝ) :
    density a m x ≤ ((m:ℝ) / n) * density a n x := by
  have hn₀ := index_pos hn
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hm
  have he : normalizer m = (m:ℝ) / n * normalizer n := by
    unfold normalizer
    have hp : 0 < Real.sqrt Real.pi := by positivity
    field_simp
    <;> ring
  have hs := pow_le_pow_left₀ hn₀.le hnm 2
  unfold density
  calc
    _ ≤ normalizer m * Real.exp (-(n:ℝ)^2*x^2 - a * radius x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (sub_le_sub_right (mul_le_mul_of_nonneg_right (neg_le_neg hs) (sq_nonneg x)) _))
        (normalizer_nonneg m)
    _ = _ := by rw [he,mul_assoc]

theorem measure_le (a : ℝ) (hn : 1 ≤ n) (hm : n ≤ m) :
    μ a m ≤ ENNReal.ofReal ((m:ℝ) / n) • μ a n := by
  have h : positiveDensity a m ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
      ENNReal.ofReal ((m:ℝ) / n) • positiveDensity a n := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [Pi.smul_apply,smul_eq_mul,positiveDensity,positiveDensity,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (m:ℝ) / n)]
    exact ENNReal.ofReal_le_ofReal (density_le a hn hm x)
  have h' := withDensity_mono h
  rw [withDensity_smul _ (positiveDensity_measurable a n)] at h'
  have hh := Measure.map_mono h' radius_measurable
  rw [Measure.map_smul _ radius_measurable.aemeasurable] at hh
  exact hh

theorem measure_add_le (a : ℝ) (hn : 1 ≤ n) (m : ℕ) :
    μ a (n+m) ≤ ENNReal.ofReal (((n+m:ℕ):ℝ) / n) • μ a n :=
  measure_le a hn (Nat.le_add_right _ _)

theorem measure_le_one (a : ℝ) (hn : 1 ≤ n) :
    μ a n ≤ ENNReal.ofReal (n:ℝ) • μ a 1 := by
  simpa only [Nat.cast_one, div_one] using measure_le a (le_refl 1) hn

end Froissart.SeedLevy
