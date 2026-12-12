module

public import Froissart.EllipseKernel
public import Froissart.EllipseWave
public import Froissart.Orthogonal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An all-spin bound with the integration measure retained

An elementary comparison with Tₙ gives the full exponential rate, with a
logarithmic loss uniform in the spin. Transfer arclength remains inside the
bound. In particular an energy-independent localization estimate can still
produce the full factor 1/s in the high-energy partial wave.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Set MeasureTheory Polynomial
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- The low-degree orthogonality condition is automatic, including n = 0. -/
theorem neumannQ_mul_poly {n : ℕ} {z : ℂ} (hz : ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ))
    {p : ℂ[X]} (hp : p.degree ≤ n) :
    p.eval z * neumannQ n z =
      (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, p.eval (x : ℂ) * (legendre n x : ℂ) / (z - x) := by
  refine neumannQ_mul_poly_of_orthogonal hz p ?_
  by_cases hp₀ : p = 0
  · simp [hp₀]
  exact integral_mul_legendre_zero_complex _ ((degree_divByMonic_lt p _ hp₀
    (by rw [degree_X_sub_C]; norm_num)).trans_le hp)

/-- A bound uniform in angle and degree on the actual complex ellipse.
The parameter d is its minimum distance from the focal segment, or any positive lower bound. -/
theorem norm_neumannQ_ellipse {α d : ℝ} (hα : 0 < α) (hd : 0 < d)
    (hda : d ≤ Real.cosh α - 1) (n : ℕ) (t : ℝ) :
    ‖neumannQ n (ellipsePath (Real.exp α) t)‖ ≤
      6 * Real.log (1 + 2 / d) * Real.exp (-(n : ℝ) * α) := by
  let z := ellipsePath (Real.exp α) t
  let p := Chebyshev.T ℂ (n : ℤ)
  have hr : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hz (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : z ≠ (x : ℂ) :=
    ellipsePath_ne_ofReal hr hx t
  have hclear : d ≤ ellipseRadius z / 2 - 1 := by
    dsimp only [z]
    rwa [ellipseRadius_ellipsePath (Real.exp_pos _), ← Real.exp_neg, ← Real.cosh_eq]
  have hP (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : ‖(legendre n x : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_eq_abs]
    exact abs_legendre_le_one n hx
  have h₁ : ‖neumannQ n z‖ ≤ 2 * Real.log (1 + 2 / d) :=
    norm_half_cauchy_le hd hclear (P := fun x => (legendre n x : ℂ)) hP
  have h₂ : ‖p.eval z‖ * ‖neumannQ n z‖ ≤ 2 * Real.log (1 + 2 / d) := by
    have hp : p.degree ≤ n := by simp [p, Chebyshev.degree_T]
    rw [← norm_mul, neumannQ_mul_poly hz hp]
    refine norm_half_cauchy_le hd hclear (P := fun x => p.eval (x : ℂ) * (legendre n x : ℂ)) ?_
    intro x hx
    rw [norm_mul]
    exact mul_le_one₀ (norm_chebyshev_real_le_one n hx) (norm_nonneg _) (hP x hx)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have h₃ : Real.exp (n * α) ≤ 2 * ‖p.eval z‖ + 1 :=
    exp_le_norm_chebyshev_ellipse hα.le n t
  change ‖neumannQ n z‖ * _ ≤ _
  exact (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)).trans (by linarith only [h₁, h₂])

/-- Transfer-vertex version of the uniform estimate. -/
theorem norm_neumannQ_transfer {s τ : ℝ} (hs : 4 < s) (hτ : 0 < τ) (n : ℕ) (t : ℝ) :
    ‖neumannQ n (ellipsePath (ellipseScale s τ) t)‖ ≤
      6 * Real.log (1 + (s - 4) / τ) * Real.exp (-(n : ℝ) * Real.arcosh (1 + 2 * τ / (s - 4))) := by
  have hd := div_pos (show 0 < 2 * τ by positivity) (sub_pos.mpr hs)
  have h := lt_add_of_pos_right (1 : ℝ) hd
  have he := norm_neumannQ_ellipse (Real.arcosh_pos h) hd (by rw [Real.cosh_arcosh h.le]; linarith) n t
  rwa [show 2 / (2 * τ / (s - 4)) = (s - 4) / τ by field_simp] at he

/-- The L¹ norm along the entire transfer contour, weighted by its actual speed. -/
def contourMass (B : Bank → Point → ℂ) (s r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π),
    ‖bankSlice B (fun _ => true) s (ellipseTransfer s r t)‖ * ‖deriv (ellipseTransfer s r) t‖

theorem contourMass_nonneg (B : Bank → Point → ℂ) (s r : ℝ) : 0 ≤ contourMass B s r :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

theorem continuous_bank_ellipse (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    (b : Bank) {s r : ℝ} (hs : 4 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4) :
    Continuous (fun t => bankSlice B b s (ellipseTransfer s r t)) :=
  (analyticOnNhd_bankSlice_ellipse h ha b hs hv).continuousOn.comp_continuous
    (continuous_ellipsePath r) fun t => (ellipseRadius_ellipsePath (zero_lt_one.trans hr) t).le

theorem continuous_deriv_ellipseTransfer (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (deriv (ellipseTransfer s r)) := by
  rw [funext (deriv_ellipseTransfer s r)]
  exact continuous_const.mul (continuous_deriv_ellipsePath hr.ne')

/-- Any uniform estimate for the kernel can be inserted into the exact contour
formula without losing the transfer Jacobian. -/
theorem partialWave_le_contourMass (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s r : ℝ} (hs : 4 < s) (hr : 1 < r) (hv : ellipseVertex s r < 4)
    {n : ℕ} {K : ℝ} (hK : ∀ t, ‖neumannQ n (ellipsePath r t)‖ ≤ K) :
    ‖partialWave B n s‖ ≤ (2 * π * Real.sqrt (s * (s - 4)))⁻¹ * (K * contourMass B s r) := by
  rw [partialWave_eq_ellipseIntegral h ha hs hr hv, norm_mul, one_div, norm_inv, norm_mul,
    norm_mul, norm_mul, norm_ofNat, norm_real, norm_real, norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [contourMass, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
  · refine .of_forall fun t _ => ?_
    rw [norm_mul, norm_mul, mul_comm _ ‖neumannQ _ _‖, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact (continuous_const.mul
      ((continuous_bank_ellipse h ha (fun _ => true) hs.le hr hv).norm.mul
        (continuous_deriv_ellipseTransfer s (zero_lt_one.trans hr)).norm)).intervalIntegrable _ _

/-- For any fixed vertex from one up to the cut, this bound holds simultaneously
for every spin and energy at or above sixteen. -/
theorem partialWave_le_integrated (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s τ : ℝ} (hs : 16 ≤ s) (hτ : 1 ≤ τ) (hcut : τ < 4) (n : ℕ) :
    ‖partialWave B n s‖ ≤ 2 / s * Real.log s *
      Real.exp (-(n : ℝ) * Real.arcosh (1 + 2 * τ / (s - 4))) *
      contourMass B s (ellipseScale s τ) := by
  have hs₀ : 0 < s := by linarith
  have hs' : 4 < s := by linarith
  have ht := zero_lt_one.trans_le hτ
  have hr := one_lt_ellipseScale hs' ht
  have hv := (ellipseVertex_ellipseScale hs' ht.le).trans_lt hcut
  have hlog : Real.log (1 + (s - 4) / τ) ≤ Real.log s := by
    have hs₄ := sub_pos.mpr hs'
    apply Real.log_le_log (by positivity)
    linarith [div_le_self hs₄.le hτ]
  have hroot : s / 2 ≤ Real.sqrt (s * (s - 4)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hconst : (2 * π * Real.sqrt (s * (s - 4)))⁻¹ * 6 ≤ 2 / s := by
    have hpos : 0 < Real.sqrt (s * (s - 4)) := by linarith
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hs₀]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le hpos.le]
  refine (partialWave_le_contourMass h ha hs' hr hv (norm_neumannQ_transfer hs' ht n)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (contourMass_nonneg _ _ _)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul hconst hlog (Real.log_nonneg (le_add_of_nonneg_right
    (div_nonneg (by linarith) ht.le))) (by positivity)

end Froissart
