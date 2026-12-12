module

public import Froissart.EllipseIntegrated
public import Froissart.BoundaryAlgebra
public import Froissart.RateFixed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ellipse bounds for a single angular summand of the seed

The contour is free to pass the first physical transfer cut when the chosen
summand is analytic there. The proof keeps the exact angular speed and phase
space factor. No crossing identity is used in this module.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedEllipse

open Complex Set MeasureTheory
open scoped Real Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- The vertex lies beyond the background threshold and below the optical cut. -/
def vertex : ℝ := 171 / 10

theorem vertex_pos : 0 < vertex := by norm_num [vertex]

theorem vertex_mem : vertex ∈ Ioo (17 : ℝ) 19 := by norm_num [vertex]

/-- Normalized integral of an individual transfer function on the physical segment. -/
def wave (g : ℂ → ℂ) (n : ℕ) (s : ℝ) : ℂ :=
  (↑(Real.sqrt ((s - 4) / s) / 4) : ℂ) *
    ∫ z in (-1 : ℝ)..1, g (transferOfCos s z) * (legendre n z : ℂ)

variable {s r τ K : ℝ} {g : ℂ → ℂ}

/-- For the original upper bank the angular integral is the Atlas partial wave. -/
theorem wave_bankSlice (B : Bank → Point → ℂ) (n : ℕ) (hs : 4 ≤ s) :
    wave (bankSlice B (fun _ => true) s) n s = partialWave B n s := by
  rw [partialWave_rescale B n hs]
  simp only [wave, transferOfCos_real, bankSlice, upperTrace]

/-- Exact contour formula for a summand with no hypothesis on its crossed term. -/
theorem wave_eq_projection (hr : 1 < r)
    (ha : AnalyticOnNhd ℂ (g ∘ transferOfCos s) {z | ellipseRadius z ≤ r + r⁻¹})
    (n : ℕ) :
    wave g n s = (↑(Real.sqrt ((s - 4) / s) / 4) : ℂ) / (π * I) *
      ∫ θ in (0 : ℝ)..(2 * π),
        g (ellipseTransfer s r θ) * neumannQ n (ellipsePath r θ) * deriv (ellipsePath r) θ := by
  have he := ellipseProjection hr ha n
  simp only [Function.comp_apply] at he
  have hp : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  unfold wave ellipseTransfer
  rw [he, ← mul_assoc, div_mul_cancel₀ _ hp]

/-- The angular speed is bounded by the major semiaxis. -/
theorem speed_le (hr : 0 < r) (θ : ℝ) :
    ‖deriv (ellipsePath r) θ‖ ≤ (r + r⁻¹) / 2 := by
  rw [deriv_ellipsePath hr.ne', norm_mul, norm_I, one_mul, norm_div, norm_ofNat]
  apply div_le_div_of_nonneg_right _ (show (0 : ℝ) ≤ 2 by norm_num)
  exact (norm_sub_le (circleMap 0 r θ) (circleMap 0 r θ)⁻¹).trans_eq
    (by rw [norm_inv, norm_circleMap_zero, abs_of_pos hr])

/-- Retain the logarithm in the Neumann bound until the vertex is fixed.
The tangent to log at 2 suffices throughout this energy range. -/
private theorem log_le (hs : 35 / 2 ≤ s) (hτ : 0 < τ) (hu : τ ≤ vertex) :
    Real.log (1 + (s - 4) / τ) ≤ 4 / 5 * ((s - 4) / τ) := by
  have hx : 2 / 3 ≤ (s - 4) / τ := by
    rw [le_div_iff₀ hτ]
    unfold vertex at hu
    linarith
  have hy : 0 < 1 + (s - 4) / τ := by linarith
  have h := Real.log_le_sub_one_of_pos (half_pos hy)
  rw [Real.log_div hy.ne' two_ne_zero] at h
  linarith only [h, hx, Real.log_two_lt_d9]

/-- At the low end of the interval the transfer speed can exceed s.
Bounding the phase space factor together with the speed avoids that loss. -/
private theorem phase_speed (hs : 35 / 2 ≤ s) (hτ : 0 < τ) (hu : τ ≤ vertex) :
    Real.sqrt ((s - 4) / s) *
      ((s - 4) * ((ellipseScale s τ + (ellipseScale s τ)⁻¹) / 2)) ≤ 5 / 2 * s := by
  have hs₀ : 0 < s := by linarith
  have hs₄ : 4 < s := by linarith
  have hphase : Real.sqrt ((s - 4) / s) ≤ (s - 2) / s := by
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg (by linarith) hs₀.le, ?_⟩
    field_simp; nlinarith
  have hv := ellipseVertex_ellipseScale hs₄ hτ.le
  unfold ellipseVertex at hv
  rw [show (s - 4) * ((ellipseScale s τ + (ellipseScale s τ)⁻¹) / 2) =
    s - 4 + 2 * τ by linarith only [hv] ]
  refine (mul_le_mul_of_nonneg_right hphase (by linarith : 0 ≤ s - 4 + 2 * τ)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hs₀]
  have hprod := mul_le_mul_of_nonneg_left hu (show 0 ≤ s - 2 by linarith)
  unfold vertex at hprod
  nlinarith only [hprod, hs, sq_nonneg (s - 35 / 2)]

/-- All nonnegative spins and every vertex in (0, 17.1] are admitted.
It suffices to have analyticity on a neighborhood of the closed ellipse. -/
theorem wave_le_closed (hs : 35 / 2 ≤ s) (hτ : 0 < τ) (hu : τ ≤ vertex)
    (ha : AnalyticOnNhd ℂ (g ∘ transferOfCos s)
      {z | ellipseRadius z ≤ ellipseScale s τ + (ellipseScale s τ)⁻¹})
    (hK : 0 ≤ K) (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖g (ellipseTransfer s (ellipseScale s τ) θ)‖ ≤ K) (n : ℕ) :
    ‖wave g n s‖ ≤ 6 * K * s / τ * Real.exp (-(n : ℝ) * Rate.α s τ) := by
  have hs₄ : 4 < s := by linarith
  let R := ellipseScale s τ
  let D := (R + R⁻¹) / 2
  let L := Real.log (1 + (s - 4) / τ)
  let X := Real.exp (-(n : ℝ) * Rate.α s τ)
  have hr : 1 < R := one_lt_ellipseScale hs₄ hτ
  have hr₀ := zero_lt_one.trans hr
  have hD : 0 < D := by dsimp only [D]; positivity
  have hL : 0 ≤ L := Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hs₄.le) hτ.le))
  have hX : 0 < X := Real.exp_pos _
  have hi (θ : ℝ) (hθ : θ ∈ Ι (0 : ℝ) (2 * π)) :
      ‖g (ellipseTransfer s R θ) * neumannQ n (ellipsePath R θ) * deriv (ellipsePath R) θ‖ ≤
        K * (6 * L * X) * D := by
    rw [uIoc_of_le Real.two_pi_pos.le] at hθ
    rw [norm_mul, norm_mul]
    have hQ : ‖neumannQ n (ellipsePath R θ)‖ ≤ 6 * L * X :=
      norm_neumannQ_transfer hs₄ hτ n θ
    exact mul_le_mul (mul_le_mul (hb θ (Ioc_subset_Icc_self hθ)) hQ (norm_nonneg _) hK)
      (speed_le hr₀ θ) (norm_nonneg _) (by positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hi
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hI
  rw [wave_eq_projection hr ha n, norm_mul, norm_div, norm_real,
    Real.norm_of_nonneg (show 0 ≤ Real.sqrt ((s - 4) / s) / 4 by positivity),
    norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans ?_
  calc
    _ = 3 * K * X * L * (Real.sqrt ((s - 4) / s) * D) := by
      field_simp [Real.pi_ne_zero]; ring
    _ ≤ 3 * K * X * (4 / 5 * ((s - 4) / τ)) * (Real.sqrt ((s - 4) / s) * D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_le hs hτ hu)
        (by positivity)) (by positivity)
    _ = 3 * K * X * (4 / 5) / τ * (Real.sqrt ((s - 4) / s) * ((s - 4) * D)) := by ring
    _ ≤ 3 * K * X * (4 / 5) / τ * (5 / 2 * s) :=
      mul_le_mul_of_nonneg_left (phase_speed hs hτ hu) (by positivity)
    _ = _ := by dsimp only [X]; ring

/-- An inverse cubic bound on the contour yields a uniform inverse square
bound for every spin, with the full exponential rate. -/
theorem wave_le_high_closed (hs : 35 / 2 ≤ s) (hτ : 0 < τ) (hu : τ ≤ vertex)
    (ha : AnalyticOnNhd ℂ (g ∘ transferOfCos s)
      {z | ellipseRadius z ≤ ellipseScale s τ + (ellipseScale s τ)⁻¹})
    (hK : 0 ≤ K) (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖g (ellipseTransfer s (ellipseScale s τ) θ)‖ ≤ K / s ^ 3) (n : ℕ) :
    ‖wave g n s‖ ≤ (6 * K / τ) / s ^ 2 * Real.exp (-(n : ℝ) * Rate.α s τ) := by
  have hs₀ : 0 < s := by linarith
  refine (wave_le_closed hs hτ hu ha (div_nonneg hK (pow_nonneg hs₀.le 3)) hb n).trans_eq ?_
  rw [show 6 * (K / s ^ 3) * s / τ = 6 * K / τ / s ^ 2 by field_simp]

/-- Compact contour bounds follow from the common amplitude's polynomial
bound on the physical domain. Every bank label is allowed, including at
simultaneous cuts. No continuity of a single chart across other charts is used. -/
theorem compact_maximum_of_block {A : Point → ℂ} {B : Bank → Point → ℂ} {p : ℝ}
    (h : AnalyticBlock p A B) (Y : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (35 / 2) Y, ∀ b : Bank, ∀ θ : ℝ,
      ‖bankSlice B b s (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K := by
  obtain ⟨C, d, hC, hd, hbound⟩ := h.polynomialBound
  refine ⟨C * (1 + |Y| + (vertex + |Y|)) ^ d, by unfold vertex; positivity, ?_⟩
  intro s hs b θ
  have hs₄ : 4 < s := by linarith [hs.1]
  have hs₀ : 0 ≤ s := by linarith
  have hsY := hs.2.trans (le_abs_self Y)
  have hs' : ‖(s : ℂ)‖ ≤ |Y| := by rw [norm_real, Real.norm_of_nonneg hs₀]; exact hsY
  have hr := zero_lt_one.trans (one_lt_ellipseScale hs₄ vertex_pos)
  have ht : ‖ellipseTransfer s (ellipseScale s vertex) θ‖ ≤ vertex + |Y| := by
    rw [norm_ellipseTransfer hs₄.le hr, ellipseVertex_ellipseScale hs₄ vertex_pos.le]
    linarith only [hsY,
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (sub_nonneg.mpr hs₄.le)]
  have hp : ((s : ℂ), ellipseTransfer s (ellipseScale s vertex) θ) ∉ domain :=
    fun he => he .s (by simpa [OnCut, coordinate] using hs₄.le)
  exact (bank_poly_bound h.boundary b hp hbound).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (add_le_add (add_le_add (le_refl 1) hs') ht) hd.le) hC.le)

end Froissart.SeedEllipse
