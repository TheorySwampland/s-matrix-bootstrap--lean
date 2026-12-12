module

public import Froissart.EllipseBound
public import Froissart.CauchyBank
public import Froissart.BoundaryLift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact transfer geometry and integrated arclength bounds

The derivative squared is the product of the direct and crossed transfers.
A quadratic power of transfer decay absorbs the arclength uniformly, even
when the right vertex tends to zero. A single power costs only a logarithm.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Set MeasureTheory
open scoped Real

private theorem norm_joukowski_sub {w : ℂ} (hw : w ≠ 0) :
    ‖joukowski w - 1‖ = (‖w‖ + ‖w‖⁻¹) / 2 - w.re / ‖w‖ := by
  have he : joukowski w - 1 = (w - 1) ^ 2 / (2 * w) := by
    unfold joukowski
    field_simp
    ring
  have hn : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * w.re := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]
    ring
  rw [he, norm_div, norm_pow, hn, norm_mul, norm_ofNat]
  field_simp [norm_ne_zero_iff.mpr hw]

theorem norm_ellipsePath_sub {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖ellipsePath r θ - 1‖ = (r + r⁻¹) / 2 - Real.cos θ := by
  rw [ellipsePath, norm_joukowski_sub (circleMap_ne_center hr.ne'),
    norm_circleMap_zero, abs_of_pos hr, circleMap_zero_re, mul_div_cancel_left₀ _ hr.ne']

theorem norm_ellipsePath_add {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖ellipsePath r θ + 1‖ = (r + r⁻¹) / 2 + Real.cos θ := by
  have h := ellipseRadius_ellipsePath hr θ
  rw [ellipseRadius, norm_ellipsePath_sub hr] at h
  linarith

theorem norm_transferOfCos {s : ℝ} (hs : 4 ≤ s) (z : ℂ) :
    ‖transferOfCos s z‖ = (s - 4) / 2 * ‖z - 1‖ := by
  rw [transferOfCos, norm_mul, norm_div, norm_ofNat, show (s : ℂ) - 4 = ((s - 4 : ℝ) : ℂ)
    by push_cast; rfl, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs)]

theorem norm_ellipseTransfer {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) (θ : ℝ) :
    ‖ellipseTransfer s r θ‖ = ellipseVertex s r + (s - 4) / 2 * (1 - Real.cos θ) := by
  rw [ellipseTransfer, norm_transferOfCos hs, norm_ellipsePath_sub hr, ellipseVertex]
  ring

theorem norm_ellipseTransfer_sin {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) (θ : ℝ) :
    ‖ellipseTransfer s r θ‖ = ellipseVertex s r + (s - 4) * Real.sin (θ / 2) ^ 2 := by
  have hc := Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  rw [norm_ellipseTransfer hs hr, hc]
  ring

theorem norm_crossed_ellipseTransfer {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) (θ : ℝ) :
    ‖4 - (s : ℂ) - ellipseTransfer s r θ‖ = ellipseVertex s r + (s - 4) / 2 * (1 + Real.cos θ) := by
  rw [ellipseTransfer, ← transferOfCos_neg, norm_transferOfCos hs, show -ellipsePath r θ - 1 = -(ellipsePath r θ + 1) by ring,
    norm_neg, norm_ellipsePath_add hr, ellipseVertex]
  ring

/-- The squared speed follows from a complex identity, so the turning points
need no separate parametrizations. -/
theorem deriv_ellipseTransfer_sq (s : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    deriv (ellipseTransfer s r) θ ^ 2 = ellipseTransfer s r θ *
      (4 - (s : ℂ) - ellipseTransfer s r θ) := by
  have hγ : deriv (ellipsePath r) θ ^ 2 = 1 - ellipsePath r θ ^ 2 := by
    rw [deriv_ellipsePath hr.ne', mul_pow, I_sq, ellipsePath, joukowski]
    have hn : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    field_simp
    ring
  rw [deriv_ellipseTransfer, mul_pow, hγ, ellipseTransfer, transferOfCos]
  ring

theorem norm_deriv_ellipseTransfer_sq (s : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖deriv (ellipseTransfer s r) θ‖ ^ 2 =
      ‖ellipseTransfer s r θ‖ * ‖4 - (s : ℂ) - ellipseTransfer s r θ‖ := by
  rw [← norm_pow, deriv_ellipseTransfer_sq s hr, norm_mul]

theorem ellipseTransfer_bounds {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r)
    (hv : ellipseVertex s r ≤ 4) (θ : ℝ) :
    ‖ellipseTransfer s r θ‖ ≤ s ∧ ‖4 - (s : ℂ) - ellipseTransfer s r θ‖ ≤ s ∧
      ‖deriv (ellipseTransfer s r) θ‖ ≤ s := by
  have ht : ‖ellipseTransfer s r θ‖ ≤ s := by
    rw [norm_ellipseTransfer hs hr]
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (sub_nonneg.mpr hs)]
  have hu : ‖4 - (s : ℂ) - ellipseTransfer s r θ‖ ≤ s := by
    rw [norm_crossed_ellipseTransfer hs hr]
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (sub_nonneg.mpr hs)]
  have hs₀ : 0 ≤ s := by linarith
  refine ⟨ht, hu, le_of_sq_le_sq ?_ hs₀⟩
  rw [norm_deriv_ellipseTransfer_sq s hr, sq s]
  exact mul_le_mul ht hu (norm_nonneg _) hs₀

/-- The transfer speed divided by a positive power of one plus the distance to zero. -/
def ellipseWeight (p : ℕ) (s r θ : ℝ) : ℝ :=
  ‖deriv (ellipseTransfer s r) θ‖ / (1 + ‖ellipseTransfer s r θ‖) ^ p

theorem continuous_ellipseWeight (p : ℕ) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (ellipseWeight p s r) := by
  have hd : Continuous (deriv (ellipseTransfer s r)) := by
    rw [funext (deriv_ellipseTransfer s r)]
    exact continuous_const.mul (continuous_deriv_ellipsePath hr.ne')
  have ht : Continuous (ellipseTransfer s r) := by
    unfold ellipseTransfer transferOfCos
    exact continuous_const.mul ((continuous_ellipsePath r).sub continuous_const)
  exact hd.norm.div ((continuous_const.add ht.norm).pow _) (fun _ => by positivity)

theorem ellipseWeight_reflect (p : ℕ) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) (θ : ℝ) :
    ellipseWeight p s r (2 * π - θ) = ellipseWeight p s r θ := by
  have hv : ‖deriv (ellipseTransfer s r) (2 * π - θ)‖ = ‖deriv (ellipseTransfer s r) θ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_deriv_ellipseTransfer_sq s hr, norm_deriv_ellipseTransfer_sq s hr,
      norm_ellipseTransfer hs hr, norm_ellipseTransfer hs hr,
      norm_crossed_ellipseTransfer hs hr, norm_crossed_ellipseTransfer hs hr, Real.cos_two_pi_sub]
  rw [ellipseWeight, ellipseWeight, hv, norm_ellipseTransfer hs hr, norm_ellipseTransfer hs hr,
    Real.cos_two_pi_sub]

theorem ellipseWeight_periodic (p : ℕ) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) :
    Function.Periodic (ellipseWeight p s r) (2 * π) := by
  intro θ
  have hv : ‖deriv (ellipseTransfer s r) (θ + 2 * π)‖ = ‖deriv (ellipseTransfer s r) θ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_deriv_ellipseTransfer_sq s hr, norm_deriv_ellipseTransfer_sq s hr,
      norm_ellipseTransfer hs hr, norm_ellipseTransfer hs hr,
      norm_crossed_ellipseTransfer hs hr, norm_crossed_ellipseTransfer hs hr, Real.cos_add_two_pi]
  rw [ellipseWeight, ellipseWeight, hv, norm_ellipseTransfer hs hr, norm_ellipseTransfer hs hr,
    Real.cos_add_two_pi]

theorem ellipseWeight_shift (p : ℕ) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) (θ : ℝ) :
    ellipseWeight p s r (θ + π) =
      ‖deriv (ellipseTransfer s r) θ‖ / (1 + ‖4 - (s : ℂ) - ellipseTransfer s r θ‖) ^ p := by
  have hv : ‖deriv (ellipseTransfer s r) (θ + π)‖ = ‖deriv (ellipseTransfer s r) θ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_deriv_ellipseTransfer_sq s hr, norm_deriv_ellipseTransfer_sq s hr,
      norm_ellipseTransfer hs hr, norm_ellipseTransfer hs hr,
      norm_crossed_ellipseTransfer hs hr, norm_crossed_ellipseTransfer hs hr, Real.cos_add_pi,
      sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  rw [ellipseWeight, hv, norm_ellipseTransfer hs hr, norm_crossed_ellipseTransfer hs hr,
    Real.cos_add_pi, sub_neg_eq_add]

theorem integral_ellipseWeight_twice (p : ℕ) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) :
    (∫ t in (0 : ℝ)..(2 * π), ellipseWeight p s r t) = 2 * ∫ t in (0 : ℝ)..π, ellipseWeight p s r t := by
  have h := continuous_ellipseWeight p s hr
  have he := intervalIntegral.integral_comp_sub_left (ellipseWeight p s r) (2 * π) (a := π)
    (b := 2 * π)
  simp_rw [ellipseWeight_reflect p hs hr, sub_self, show 2 * π - π = π by ring] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 π)
    (h.intervalIntegrable π (2 * π)), he, two_mul]

theorem integral_ellipseWeight_shift (p : ℕ) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) :
    (∫ t in (0 : ℝ)..(2 * π), ellipseWeight p s r (t + π)) =
      ∫ t in (0 : ℝ)..(2 * π), ellipseWeight p s r t := by
  rw [intervalIntegral.integral_comp_add_right (ellipseWeight p s r), zero_add, add_comm]
  simpa only [zero_add] using (ellipseWeight_periodic p hs hr).intervalIntegral_add_eq π 0

/-- One half of the contour is enough for the comparison with a straight half-line. -/
theorem ellipseWeight_half_bound {s r : ℝ} (hs : 16 ≤ s) (hr : 1 < r)
    (hv : ellipseVertex s r ≤ 4) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) π) :
    let a := Real.sqrt (s - 4) / π
    ellipseWeight 1 s r θ ≤ 4 * π * (a * (1 + a * θ)⁻¹) ∧
    ellipseWeight 2 s r θ ≤ 2 * π * (a * (1 + (a * θ) ^ 2)⁻¹) := by
  have hs₄ : 4 < s := by linarith
  have hd := sub_pos.mpr hs₄
  have hr₀ := zero_lt_one.trans hr
  have hθ₀ := hθ.1
  let a := Real.sqrt (s - 4) / π
  have ha : 0 < a := by unfold a; positivity
  let t := ‖ellipseTransfer s r θ‖
  let v := ‖deriv (ellipseTransfer s r) θ‖
  have ht : 0 ≤ t := norm_nonneg _
  have hx : (a * θ) ^ 2 ≤ t := by
    have h₀ : 0 ≤ ellipseVertex s r := mul_nonneg (by positivity)
      (sub_nonneg.mpr (ellipse_sum_gt_two hr).le)
    have hsin : θ / π ≤ Real.sin (θ / 2) := by
      have he : θ / π = 2 / π * (θ / 2) := by ring
      exact he.trans_le (Real.mul_le_sin (by positivity) (by linarith [hθ.2]))
    rw [show a * θ = Real.sqrt (s - 4) * (θ / π) by unfold a; ring,
      mul_pow, Real.sq_sqrt hd.le]
    unfold t
    rw [norm_ellipseTransfer_sin hs₄.le hr₀]
    exact le_add_of_nonneg_of_le h₀
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsin 2) hd.le)
  have hvel : v ≤ 2 * Real.sqrt (s - 4) * Real.sqrt t := by
    apply le_of_sq_le_sq _ (by positivity)
    have hu := (ellipseTransfer_bounds hs₄.le hr₀ hv θ).2.1
    unfold v
    rw [norm_deriv_ellipseTransfer_sq s hr₀, mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt ht,
      mul_comm (_ ^ 2 * (s - 4)) t]
    exact mul_le_mul_of_nonneg_left (hu.trans (by linarith)) ht
  have htl : Real.sqrt t ≤ 1 + t := by
    nlinarith [sq_nonneg (Real.sqrt t - 1), Real.sq_sqrt ht]
  have hprod : Real.sqrt t * (1 + a * θ) ≤ 2 * (1 + t) := by
    calc
      _ ≤ Real.sqrt t * (1 + Real.sqrt t) := by
        gcongr
        exact Real.le_sqrt_of_sq_le hx
      _ ≤ _ := by rw [mul_add, mul_one, Real.mul_self_sqrt ht]; linarith
  have haπ : π * a = Real.sqrt (s - 4) := by
    unfold a
    field_simp [Real.pi_pos.ne']
  constructor
  · change v / (1 + t) ^ 1 ≤ 4 * π * (a * (1 + a * θ)⁻¹)
    rw [pow_one, ← mul_assoc, mul_assoc 4, haπ, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hvel (by positivity : 0 ≤ 1 + a * θ)).trans
      (by linarith only [mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg (s - 4))])
  · change v / (1 + t) ^ 2 ≤ 2 * π * (a * (1 + (a * θ) ^ 2)⁻¹)
    rw [← mul_assoc, mul_assoc 2, haπ, ← div_eq_mul_inv]
    calc
      _ ≤ 2 * Real.sqrt (s - 4) * (1 + t) / (1 + t) ^ 2 := by
        exact div_le_div_of_nonneg_right
          (hvel.trans (mul_le_mul_of_nonneg_left htl (by positivity))) (by positivity)
      _ = 2 * Real.sqrt (s - 4) / (1 + t) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

private theorem integral_scaled_inv (a : ℝ) (ha : 0 < a) :
    (∫ θ in (0 : ℝ)..π, a * (1 + a * θ)⁻¹) = Real.log (1 + a * π) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_left (f := fun x => (1 + x)⁻¹),
    mul_zero, intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹),
    add_zero, integral_inv_of_pos (by norm_num) (by positivity), div_one]

private theorem integral_scaled_inv_sq (a : ℝ) :
    (∫ θ in (0 : ℝ)..π, a * (1 + (a * θ) ^ 2)⁻¹) = Real.arctan (a * π) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_left (f := fun x => (1 + x ^ 2)⁻¹),
    mul_zero, integral_inv_one_add_sq, Real.arctan_zero, sub_zero]

/-- Uniform bound for any transfer vertex below the cut. The exponent 2
is sufficient for the weighted L¹ estimate on a row with cubic decay. -/
theorem integral_ellipseWeight_two {s r : ℝ} (hs : 16 ≤ s) (hr : 1 < r)
    (hv : ellipseVertex s r ≤ 4) :
    (∫ t in (0 : ℝ)..(2 * π), ellipseWeight 2 s r t) ≤ 2 * π ^ 2 := by
  let a := Real.sqrt (s - 4) / π
  have hc : Continuous (fun θ => 2 * π * (a * (1 + (a * θ) ^ 2)⁻¹)) :=
    continuous_const.mul (continuous_const.mul
      ((by fun_prop : Continuous fun θ => 1 + (a * θ) ^ 2).inv₀ (fun _ => by positivity)))
  have h := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    ((continuous_ellipseWeight 2 s (zero_lt_one.trans hr)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) fun θ hθ => (ellipseWeight_half_bound hs hr hv hθ).2
  rw [intervalIntegral.integral_const_mul, integral_scaled_inv_sq] at h
  rw [integral_ellipseWeight_twice 2 (by linarith : 4 ≤ s) (zero_lt_one.trans hr)]
  linarith only [h, mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (a * π)).le Real.pi_pos.le]

/-- The compact single-spectral term need only decay like one inverse power.
Its contour cost is at most logarithmic. -/
theorem integral_ellipseWeight_one {s r : ℝ} (hs : 16 ≤ s) (hr : 1 < r)
    (hv : ellipseVertex s r ≤ 4) :
    (∫ t in (0 : ℝ)..(2 * π), ellipseWeight 1 s r t) ≤ 8 * π * Real.log s := by
  let a := Real.sqrt (s - 4) / π
  have hs₄ : 0 < s - 4 := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hc : ContinuousOn (fun θ => 4 * π * (a * (1 + a * θ)⁻¹)) (Icc (0 : ℝ) π) :=
    continuousOn_const.mul (continuousOn_const.mul
      ((by fun_prop : ContinuousOn (fun θ => 1 + a * θ) (Icc (0 : ℝ) π)).inv₀
        (fun θ hθ => by have := hθ.1; positivity)))
  have h := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    ((continuous_ellipseWeight 1 s (zero_lt_one.trans hr)).intervalIntegrable _ _)
    (hc.intervalIntegrable_of_Icc Real.pi_pos.le) fun θ hθ => (ellipseWeight_half_bound hs hr hv hθ).1
  rw [intervalIntegral.integral_const_mul, integral_scaled_inv a ha] at h
  have hlog : Real.log (1 + a * π) ≤ Real.log s := by
    apply Real.log_le_log (by positivity)
    unfold a
    rw [div_mul_cancel₀ _ Real.pi_pos.ne']
    nlinarith [sq_nonneg (Real.sqrt (s - 4) - 1), Real.sq_sqrt hs₄.le]
  rw [integral_ellipseWeight_twice 1 (by linarith : 4 ≤ s) (zero_lt_one.trans hr)]
  linarith only [h, mul_le_mul_of_nonneg_left hlog Real.pi_pos.le]

end Froissart

/-!
## The integrated upper estimate for all spins

The hypotheses concern only the size of the correction on one ellipse.
A pair of inverse-square weights models the filtered rows at either endpoint,
a pair of inverse-linear weights accommodates the compact lift, and a uniform
term of size 1/s is allowed across the entire contour.
-/

namespace Froissart

open Set MeasureTheory
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Simultaneous decay measured in transfer and crossed transfer. -/
def endpointEnvelope (p : ℕ) (s : ℝ) (t : ℂ) : ℝ :=
  1 / (1 + ‖t‖) ^ p + 1 / (1 + ‖4 - (s : ℂ) - t‖) ^ p

/-- The arclength-weighted envelope for a single nonnegative power. -/
def pairedWeight (p : ℕ) (s r θ : ℝ) : ℝ :=
  endpointEnvelope p s (ellipseTransfer s r θ) * ‖deriv (ellipseTransfer s r) θ‖

theorem pairedWeight_eq (p : ℕ) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) (θ : ℝ) :
    pairedWeight p s r θ = ellipseWeight p s r θ + ellipseWeight p s r (θ + π) := by
  rw [pairedWeight, endpointEnvelope, ellipseWeight_shift p hs hr, ellipseWeight]
  ring

theorem continuous_pairedWeight (p : ℕ) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) :
    Continuous (pairedWeight p s r) := by
  have hc := continuous_ellipseWeight p s hr
  exact (hc.add (hc.comp (continuous_id'.add (continuous_const (y := π))))).congr
    fun θ => (pairedWeight_eq p hs hr θ).symm

theorem integral_pairedWeight (p : ℕ) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..(2 * π), pairedWeight p s r θ) =
      2 * ∫ θ in (0 : ℝ)..(2 * π), ellipseWeight p s r θ := by
  have hc := continuous_ellipseWeight p s hr
  simp_rw [pairedWeight_eq p hs hr]
  have hi : IntervalIntegrable (fun θ => ellipseWeight p s r (θ + π)) volume 0 (2 * π) :=
    (hc.comp (continuous_id'.add (continuous_const (y := π)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) hi,
    integral_ellipseWeight_shift p hs hr, ← two_mul]

private theorem log_ge_one_of_sixteen {s : ℝ} (hs : 16 ≤ s) : 1 ≤ Real.log s := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ)⁻¹)
  rw [Real.log_inv] at hl
  refine le_trans ?_ (Real.log_le_log (by norm_num : 0 < (4 : ℝ)^2) (by linarith))
  rw [Real.log_pow]
  norm_num
  linarith

theorem integral_localization {s r p : ℝ} (hs : 16 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r ≤ 4)
    (hp : 0 ≤ p) :
    (∫ θ in (0 : ℝ)..(2 * π), s ^ p * pairedWeight 2 s r θ + pairedWeight 1 s r θ + 1) ≤
      (4 * π ^ 2 + 18 * π) * Real.log s * s ^ p := by
  have hs₄ : 4 ≤ s := by linarith
  have hr₀ := zero_lt_one.trans hr
  have hl := log_ge_one_of_sixteen hs
  have hsp := Real.one_le_rpow (show 1 ≤ s by linarith) hp
  have h2 := (continuous_pairedWeight 2 hs₄ hr₀).intervalIntegrable 0 (2 * π) (μ := volume)
  have h1 := (continuous_pairedWeight 1 hs₄ hr₀).intervalIntegrable 0 (2 * π) (μ := volume)
  rw [intervalIntegral.integral_add ((h2.const_mul _).add h1) intervalIntegrable_const,
    intervalIntegral.integral_add (h2.const_mul _) h1, intervalIntegral.integral_const_mul,
    integral_pairedWeight 2 hs₄ hr₀, integral_pairedWeight 1 hs₄ hr₀,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hleft := mul_le_mul_of_nonneg_left (integral_ellipseWeight_two hs hr hv)
    (zero_le_one.trans hsp)
  have hright := integral_ellipseWeight_one hs hr hv
  have ha := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ π ^ 2 * s ^ p from mul_nonneg (sq_nonneg _) (zero_le_one.trans hsp))
  have hb := mul_le_mul_of_nonneg_right hsp
    (show 0 ≤ π * Real.log s from mul_nonneg Real.pi_pos.le (zero_le_one.trans hl))
  have hc := mul_le_mul_of_nonneg_left hl Real.pi_pos.le
  linarith only [hleft, hright, ha, hb, hc]

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

/-- A pointwise endpoint estimate implies the required arclength bound. -/
theorem contourMass_le_localized (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s r p D : ℝ} (hs : 16 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4)
    (hp : 0 ≤ p) (hD : 0 ≤ D)
    (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      let t := ellipseTransfer s r θ
      ‖bankSlice B (fun _ => true) s t‖ ≤
        D * (s ^ p * endpointEnvelope 2 s t + endpointEnvelope 1 s t + 1 / s)) :
    contourMass B s r ≤ D * ((4 * π ^ 2 + 18 * π) * Real.log s * s ^ p) := by
  have hs₄ : 4 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  have hr₀ := zero_lt_one.trans hr
  have hc := continuous_bank_ellipse h ha (fun _ => true) hs₄ hr hv
  have hd := continuous_deriv_ellipseTransfer s hr₀
  have h₂ := continuous_pairedWeight 2 hs₄ hr₀
  have h₁ := continuous_pairedWeight 1 hs₄ hr₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_localization hs hr hv.le hp) hD)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
  · exact (hc.norm.mul hd.norm).intervalIntegrable _ _
  · exact (continuous_const.mul (((continuous_const.mul h₂).add h₁).add
      (continuous_const (y := (1 : ℝ))))).intervalIntegrable _ _
  intro θ hθ
  refine (mul_le_mul_of_nonneg_right (hb θ hθ) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [add_mul, add_mul, mul_assoc, one_div, inv_mul_eq_div, pairedWeight, pairedWeight]
  exact add_le_add le_rfl ((div_le_one hs₀).mpr (ellipseTransfer_bounds hs₄ hr₀ hv.le θ).2.2)

/-- A contour mass estimate of the stated scale costs only one power of log
and gives the factor 1/s before the exponential spin decay. -/
theorem partialWave_le_of_mass (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s τ p M C ε : ℝ} (hs : 16 ≤ s) (hτ : 1 ≤ τ) (hcut : τ < 4)
    (hb : contourMass B s (ellipseScale s τ) ≤ C * ε ^ 2 * Real.log s ^ M * s ^ p) (n : ℕ) :
    ‖partialWave B n s‖ ≤ 2 * C * ε ^ 2 * Real.log s ^ (M + 1) * s ^ (p - 1) *
      Real.exp (-(n : ℝ) * Real.arcosh (1 + 2 * τ / (s - 4))) := by
  have hs₀ : 0 < s := by linarith
  have hl := Real.log_pos (show 1 < s by linarith)
  refine (partialWave_le_integrated h ha hs hτ hcut n).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  rw [Real.rpow_add_one hl.ne', Real.rpow_sub_one hs₀.ne']
  ring

/-- The fixed cost of a pointwise bound by the three terms in the estimate. -/
def localizationCost (C : ℝ) : ℝ := 2 * ((4 * π ^ 2 + 18 * π) * C)

/-- One pointwise envelope at one vertex controls every spin in the actual
Atlas projection. The exponent p need only be nonnegative here. -/
theorem partialWave_le_localized (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s τ p M C ε : ℝ} (hs : 16 ≤ s) (hτ : 1 ≤ τ) (hcut : τ < 4) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      let t := ellipseTransfer s (ellipseScale s τ) θ
      ‖bankSlice B (fun _ => true) s t‖ ≤ C * ε ^ 2 * Real.log s ^ M *
        (s ^ p * endpointEnvelope 2 s t + endpointEnvelope 1 s t + 1 / s)) (n : ℕ) :
    ‖partialWave B n s‖ ≤ localizationCost C * ε ^ 2 * Real.log s ^ (M + 2) * s ^ (p - 1) *
      Real.exp (-(n : ℝ) * Real.arcosh (1 + 2 * τ / (s - 4))) := by
  have hs₄ : 4 < s := by linarith
  have ht := zero_lt_one.trans_le hτ
  have hl := Real.log_pos (show 1 < s by linarith)
  have hmass := contourMass_le_localized h ha hs (one_lt_ellipseScale hs₄ ht)
    ((ellipseVertex_ellipseScale hs₄ ht.le).trans_lt hcut) hp
    (show 0 ≤ C * ε ^ 2 * Real.log s ^ M by positivity) hb
  unfold localizationCost
  rw [show M + 2 = M + 1 + 1 by ring]
  refine partialWave_le_of_mass h ha hs hτ hcut ?_ n
  rw [Real.rpow_add_one hl.ne']
  exact hmass.trans_eq (by ring)

end Froissart

/-!
## Decay on every lip of a compact spectrum

The uniform Cauchy estimate controls finite distances. Outside an explicit
disk, separation from the support gives one full inverse power of decay.
This applies to both sides, including tangential approach to the real axis.
-/

namespace Froissart

open Set MeasureTheory
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Cauchy.Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Compact support upgrades the uniform estimate to global inverse-linear
decay. The density may take values in a Banach space. -/
theorem bank_decay {f : ℝ → E} {μ C R : ℝ} (hf : Regular f μ C) (hR : 0 ≤ R)
    (hs : tsupport f ⊆ Icc (-R) R) (b : Bool) (z : ℂ) :
    ‖bank f b z‖ ≤ (2 + 2 * R) * (factor μ / 2 * C + ∫ x, ‖f x‖) / (1 + ‖z‖) := by
  have hz : 0 < 1 + ‖z‖ := by positivity
  have hC := hf.nonneg
  have hμ := factor_nonneg μ
  have hm : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
  have hM : 0 ≤ factor μ / 2 * C + ∫ x, ‖f x‖ := by positivity
  rcases le_or_gt ‖z‖ (1 + 2 * R) with h|h
  · refine (hf.bank_bound b z).trans ((le_div_iff₀ hz).mpr ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hM
  have hsep (x : ℝ) (hx : x ∈ tsupport f) : (1 + ‖z‖) / 2 ≤ ‖(x : ℂ) - z‖ := by
    have hx' : ‖(x : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr (hs hx)
    rw [norm_sub_rev]
    exact (show (1 + ‖z‖) / 2 ≤ ‖z‖ - ‖(x : ℂ)‖ by linarith).trans (norm_sub_norm_le _ _)
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have hoff : z ∉ ((↑) : ℝ → ℂ) '' tsupport f := by
    rintro ⟨x, hx, he⟩
    have h₀ := hsep x hx
    rw [he, sub_self, norm_zero] at h₀
    linarith
  rw [bank_off hf.integral hc b hoff]
  refine (norm_transform_le_of_dist hf.integral (by positivity : 0 < (1 + ‖z‖) / 2)
    (fun x hx => hsep x (subset_tsupport f hx))).trans ?_
  rw [inv_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul (by linarith)
    (le_add_of_nonneg_left (by positivity)) hm (by positivity)) hz.le

end Cauchy.Regular

/-- A compact crossing lift contributes an inverse-linear weight at both
transfer endpoints and a uniform term of order 1/s. -/
theorem norm_channelBanks_le {G : Bool → ℂ → ℂ} {K s : ℝ}
    (hG : ∀ z : ℂ, ‖G true z‖ ≤ K / (1 + ‖z‖)) (hK : 0 ≤ K) (hs : 0 < s) (t : ℂ) :
    ‖bankSlice (channelBanks G) (fun _ => true) s t‖ ≤
      K * (endpointEnvelope 1 s t + 1 / s) := by
  have h₀ : ‖G true s‖ ≤ K / s := by
    refine (hG s).trans (div_le_div_of_nonneg_left hK hs ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
    linarith
  simp only [bankSlice, channelBanks, coordinate, endpointEnvelope, pow_one]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₀ (hG t)))
    (hG _)).trans_eq ?_)
  ring

/-- No high-energy power is required for the compact lift. -/
theorem contourMass_channelBanks_le {F : ℂ → ℂ} {G : Bool → ℂ → ℂ} {a K s r : ℝ}
    (h : AnalyticBlock a (channelSum F) (channelBanks G))
    (hG : ∀ z : ℂ, ‖G true z‖ ≤ K / (1 + ‖z‖)) (hK : 0 ≤ K)
    (hs : 16 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4) :
    contourMass (channelBanks G) s r ≤ K * ((4 * π ^ 2 + 18 * π) * Real.log s) := by
  have h₀ : 0 < s := by linarith
  have hm := contourMass_le_localized h.boundary h.holomorphic hs hr hv (le_refl (0 : ℝ)) hK
    (fun θ _ => (norm_channelBanks_le hG hK h₀ (ellipseTransfer s r θ)).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (le_add_of_nonneg_left (by unfold endpointEnvelope; positivity)) le_rfl) hK))
  simpa only [Real.rpow_zero, mul_one] using hm

end Froissart

/-!
## Compact energy and the physical threshold

A uniform bound on a single ellipse is sufficient on compact energy intervals.
Before estimating by the upper endpoint we keep the square root of s(s−4),
which is important when s approaches the two-particle threshold.
-/

namespace Froissart

open Set MeasureTheory
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

theorem contourMass_le_maximum (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    {s r K : ℝ} (hs : 4 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4) (hK : 0 ≤ K)
    (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖bankSlice B (fun _ => true) s (ellipseTransfer s r θ)‖ ≤ K) :
    contourMass B s r ≤ 2 * π * (K * s) := by
  have hr₀ := zero_lt_one.trans hr
  have hc := (continuous_bank_ellipse h ha (fun _ => true) hs hr hv).norm
  have hd := (continuous_deriv_ellipseTransfer s hr₀).norm
  have hm := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    ((hc.mul hd).intervalIntegrable _ _)
    (show IntervalIntegrable (fun _ : ℝ => K * s) volume 0 (2 * π) from intervalIntegrable_const)
    fun θ hθ => mul_le_mul (hb θ hθ) (ellipseTransfer_bounds hs hr₀ hv.le θ).2.2
      (norm_nonneg _) hK
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  exact hm

/-- A compact energy estimate retaining the threshold square root. The
ellipse may be arbitrarily close to the first crossed cut. -/
theorem partialWave_le_ellipseMaximum (h : HasBankValues A B)
    (ha : DifferentiableOn ℂ A domain) {s τ K : ℝ} (hs : 4 < s) (hτ : 0 < τ) (hcut : τ < 4)
    (hK : 0 ≤ K) (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖bankSlice B (fun _ => true) s (ellipseTransfer s (ellipseScale s τ) θ)‖ ≤ K) (n : ℕ) :
    ‖partialWave B n s‖ ≤ 6 * K * Real.sqrt (s * (s - 4)) / τ *
      Real.exp (-(n : ℝ) * Real.arcosh (1 + 2 * τ / (s - 4))) := by
  have hs₀ : 0 < s := by linarith
  have hd := sub_pos.mpr hs
  have hr := one_lt_ellipseScale hs hτ
  have hv := (ellipseVertex_ellipseScale hs hτ.le).trans_lt hcut
  let X := Real.exp (-(n : ℝ) * Real.arcosh (1 + 2 * τ / (s - 4)))
  have hX : 0 < X := Real.exp_pos _
  have hl : Real.log (1 + (s - 4) / τ) ≤ (s - 4) / τ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (s - 4) / τ by positivity)]
  have hQ (θ : ℝ) : ‖neumannQ n (ellipsePath (ellipseScale s τ) θ)‖ ≤
      6 * ((s - 4) / τ) * X :=
    (norm_neumannQ_transfer hs hτ n θ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by norm_num)) hX.le)
  have hmass := contourMass_le_maximum h ha hs.le hr hv hK hb
  refine (partialWave_le_contourMass h ha hs hr hv hQ).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by positivity))
    (by positivity)).trans_eq ?_
  calc
    _ = 6 * K * (s * (s - 4) / Real.sqrt (s * (s - 4))) / τ * X := by
      field_simp
    _ = _ := by rw [Real.div_sqrt]

/-- The constant on the whole energy interval is independent of spin and of
the coupling that scales the correction. -/
theorem partialWave_le_ellipseCompact (h : HasBankValues A B)
    (ha : DifferentiableOn ℂ A domain) {s S τ K ε : ℝ} (hs : 4 < s) (hS : s ≤ S)
    (hτ : 0 < τ) (hcut : τ < 4) (hK : 0 ≤ K) (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖bankSlice B (fun _ => true) s (ellipseTransfer s (ellipseScale s τ) θ)‖ ≤ K * ε ^ 2)
    (n : ℕ) :
    ‖partialWave B n s‖ ≤ (6 * K * S / τ) * ε ^ 2 *
      Real.exp (-(n : ℝ) * Real.arcosh (1 + 2 * τ / (s - 4))) := by
  have hsq : Real.sqrt (s * (s - 4)) ≤ s :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine (partialWave_le_ellipseMaximum h ha hs hτ hcut (by positivity) hb n).trans ?_
  rw [show 6 * K * S / τ * ε ^ 2 = 6 * (K * ε ^ 2) * S / τ by ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hsq.trans hS) (by positivity)) hτ.le) (Real.exp_pos _).le

end Froissart
