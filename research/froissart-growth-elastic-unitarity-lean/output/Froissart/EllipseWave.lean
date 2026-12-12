module

public import Froissart.EllipseBank
public import Froissart.EllipseProjection
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The partial wave as an integrated transfer-ellipse projection

This uses the original amplitude and its upper bank throughout. Neither a
separate extension in transfer nor the unitarity fields are hypotheses.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Set
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

/-- Affine change from the cosine variable to physical momentum transfer. -/
def transferOfCos (s : ℝ) (z : ℂ) : ℂ := ((s : ℂ) - 4) / 2 * (z - 1)

/-- The right vertex in transfer, also the right vertex in the crossed channel. -/
def ellipseVertex (s r : ℝ) : ℝ := (s - 4) / 4 * (r + r⁻¹ - 2)

/-- The transfer contour, parametrized from 0 to 2π. -/
def ellipseTransfer (s r θ : ℝ) : ℂ := transferOfCos s (ellipsePath r θ)

/-- The energy-dependent exponential radius for a prescribed positive vertex. -/
def ellipseScale (s τ : ℝ) : ℝ := Real.exp (Real.arcosh (1 + 2 * τ / (s - 4)))

theorem transferOfCos_real (s x : ℝ) :
    transferOfCos s x = (((s - 4) / 2 * (x - 1) : ℝ) : ℂ) := by
  unfold transferOfCos
  push_cast
  rfl

theorem transferOfCos_re (s : ℝ) (z : ℂ) :
    (transferOfCos s z).re = (s - 4) / 2 * (z.re - 1) := by
  simp [transferOfCos, mul_re, div_ofNat_re, div_ofNat_im]

theorem transferOfCos_neg (s : ℝ) (z : ℂ) :
    transferOfCos s (-z) = 4 - (s : ℂ) - transferOfCos s z := by
  unfold transferOfCos
  ring

theorem one_lt_ellipseScale {s τ : ℝ} (hs : 4 < s) (hτ : 0 < τ) : 1 < ellipseScale s τ :=
  Real.one_lt_exp_iff.mpr (Real.arcosh_pos (lt_add_of_pos_right 1
    (div_pos (by positivity) (sub_pos.mpr hs))))

theorem ellipseVertex_ellipseScale {s τ : ℝ} (hs : 4 < s) (hτ : 0 ≤ τ) :
    ellipseVertex s (ellipseScale s τ) = τ := by
  have h := Real.cosh_arcosh (show 1 ≤ 1 + 2 * τ / (s - 4) from
    le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr hs.le)))
  rw [Real.cosh_eq, Real.exp_neg, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)] at h
  unfold ellipseVertex ellipseScale
  rw [h]
  have := sub_pos.mpr hs
  field_simp
  ring

theorem deriv_ellipseTransfer (s r θ : ℝ) :
    deriv (ellipseTransfer s r) θ = ((s : ℂ) - 4) / 2 * deriv (ellipsePath r) θ := by
  unfold ellipseTransfer transferOfCos
  rw [deriv_const_mul_field, deriv_sub_const]

theorem ellipseVertex_bound {s r : ℝ} (hs : 4 ≤ s) {z : ℂ}
    (hz : ellipseRadius z ≤ r + r⁻¹) :
    (transferOfCos s z).re ≤ ellipseVertex s r ∧
    (4 - (s : ℂ) - transferOfCos s z).re ≤ ellipseVertex s r := by
  have h := abs_le.mp (abs_re_le_norm (z - 1))
  have h' := abs_le.mp (abs_re_le_norm (z + 1))
  simp only [sub_re, add_re, one_re] at h h'
  unfold ellipseRadius at hz
  have hup : 2 * z.re ≤ r + r⁻¹ := by linarith
  have hlo : 2 * -z.re ≤ r + r⁻¹ := by linarith
  rw [← transferOfCos_neg, transferOfCos_re, transferOfCos_re, neg_re]
  unfold ellipseVertex
  constructor
  · linarith [mul_le_mul_of_nonneg_left hup (sub_nonneg.mpr hs)]
  · linarith [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hs)]

theorem mapsTo_transferOfCos {s r : ℝ} (hs : 4 ≤ s) (hv : ellipseVertex s r < 4) :
    MapsTo (transferOfCos s) {z | ellipseRadius z ≤ r + r⁻¹} (transferDomain s) := by
  intro z hz
  obtain ⟨ht, hu⟩ := ellipseVertex_bound hs hz
  exact ⟨fun h => (ht.trans_lt hv).not_ge h.2, fun h => (hu.trans_lt hv).not_ge h.2⟩

theorem analyticOnNhd_bankSlice_ellipse (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    (b : Bank) {s r : ℝ} (hs : 4 ≤ s) (hv : ellipseVertex s r < 4) :
    AnalyticOnNhd ℂ (bankSlice B b s ∘ transferOfCos s) {z | ellipseRadius z ≤ r + r⁻¹} := by
  intro z hz
  exact ((analyticOnNhd_bankSlice h ha b hs) _ (mapsTo_transferOfCos hs hv hz)).comp
    (show AnalyticAt ℂ (transferOfCos s) z by unfold transferOfCos; fun_prop)

/-- Normalized angular version, with no division by s−4 at threshold. -/
theorem partialWave_eq_ellipseProjection (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s r : ℝ} (hs : 4 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4) (n : ℕ) :
    partialWave B n s = (↑(Real.sqrt ((s - 4) / s) / 4) : ℂ) / (π * I) *
      ∫ θ in (0 : ℝ)..(2 * π),
        bankSlice B (fun _ => true) s (ellipseTransfer s r θ) *
          neumannQ n (ellipsePath r θ) * deriv (ellipsePath r) θ := by
  have hf := analyticOnNhd_bankSlice_ellipse h ha (fun _ => true) hs hv
  have he := ellipseProjection hr hf n
  simp only [Function.comp_apply, transferOfCos_real] at he
  unfold ellipseTransfer
  rw [he, partialWave_rescale B n hs]
  have hp : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  rw [← mul_assoc, div_mul_cancel₀ _ hp]
  rfl

private theorem phaseSpace_ellipse {s : ℝ} (hs : 4 < s) :
    (↑(Real.sqrt ((s - 4) / s) / 4) : ℂ) / (π * I) =
      1 / (2 * π * I * (Real.sqrt (s * (s - 4)) : ℂ)) * (((s : ℂ) - 4) / 2) := by
  have hs₀ : 0 < s := by linarith
  have hs₄ := sub_pos.mpr hs
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp' : (Real.sqrt (s * (s - 4)) : ℂ) ≠ 0 := by exact_mod_cast (by positivity :
    Real.sqrt (s * (s - 4)) ≠ 0)
  have hsq : (Real.sqrt ((s - 4) / s) : ℂ) * (Real.sqrt (s * (s - 4)) : ℂ) = (s : ℂ) - 4 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show (s - 4) / s * (s * (s - 4)) =
      (s - 4) ^ 2 by field_simp, Real.sqrt_sq hs₄.le]
    push_cast
    rfl
  rw [ofReal_div, ofReal_ofNat]
  field_simp [I_ne_zero]
  linear_combination 4 * hsq

/-- Exact transfer-contour projection, keeping the Jacobian inside the integral.
This is the normalization in the manuscript's integrated contour estimate. -/
theorem partialWave_eq_ellipseIntegral (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s r : ℝ} (hs : 4 < s) (hr : 1 < r) (hv : ellipseVertex s r < 4) (n : ℕ) :
    partialWave B n s =
      1 / (2 * π * I * (Real.sqrt (s * (s - 4)) : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * π),
        bankSlice B (fun _ => true) s (ellipseTransfer s r θ) *
          neumannQ n (ellipsePath r θ) * deriv (ellipseTransfer s r) θ := by
  rw [partialWave_eq_ellipseProjection h ha hs.le hr hv, phaseSpace_ellipse hs, mul_assoc,
    ← intervalIntegral.integral_const_mul]
  refine congrArg (fun z : ℂ => 1 / (2 * π * I * (Real.sqrt (s * (s - 4)) : ℂ)) * z)
    (intervalIntegral.integral_congr fun θ _ => ?_)
  rw [deriv_ellipseTransfer]
  ring

end Froissart
