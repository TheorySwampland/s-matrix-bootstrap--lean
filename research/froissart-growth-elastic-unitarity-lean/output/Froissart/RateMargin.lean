module

public import Froissart.Rate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from two power estimates to a uniform quadratic margin

These are conditional estimates on complex waves. The onset depends only on the
given constants and the uniform exponent gap. It works simultaneously for all
subsequent choices of the coupling, including zero, without division by absorption.
-/

@[expose] public section

noncomputable section

open Real Filter Set

namespace Froissart.Rate

/-- Uniform comparison allowing arbitrary powers of the logarithm in both estimates.
The two energy exponents `a` and `d'` may vary with the energy, spin and coupling.
A larger multiplier `B` specifies a stronger margin. -/
theorem uniform_power (C R M N : ℝ) {B c' δ : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c') (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Icc 0 R, ∀ a d' : ℝ, δ + 2 * a ≤ d' →
      B * (C * ε ^ 2 * log s ^ M * s ^ a) ^ 2 ≤ c' * ε ^ 2 * log s ^ N * s ^ d' := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2 * M - N) hδ).const_mul_left (B * C ^ 2 * R ^ 2)
  filter_upwards [eventually_gt_atTop (1 : ℝ), ho.bound hc] with s hs hlog
  have hs' := zero_lt_one.trans hs
  have hl := log_pos hs
  change ‖B * C ^ 2 * R ^ 2 * log s ^ (2 * M - N)‖ ≤ c' * ‖s ^ δ‖ at hlog
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hlog
  intro ε hε a d' hgap
  have he := hε.1
  have hconst : B * C ^ 2 * ε ^ 2 * log s ^ (2 * M - N) ≤ c' * s ^ δ := by
    apply le_trans _ hlog
    gcongr
    exact hε.2
  calc
    B * (C * ε ^ 2 * log s ^ M * s ^ a) ^ 2 =
        (B * C ^ 2 * ε ^ 2 * log s ^ (2 * M - N)) *
          (ε ^ 2 * log s ^ N * s ^ (2 * a)) := by
      have h₁ : log s ^ (2 * M - N) * log s ^ N = (log s ^ M) ^ 2 := by
        rw [← Real.rpow_add hl, sub_add_cancel, two_mul, Real.rpow_add hl, sq]
      have h₂ : s ^ (2 * a) = (s ^ a) ^ 2 := by rw [two_mul, Real.rpow_add hs', sq]
      rw [h₂]
      calc
        _ = B * C ^ 2 * ε ^ 4 * (log s ^ M) ^ 2 * (s ^ a) ^ 2 := by ring
        _ = _ := by rw [← h₁]; ring
    _ ≤ (c' * s ^ δ) * (ε ^ 2 * log s ^ N * s ^ (2 * a)) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = c' * ε ^ 2 * log s ^ N * s ^ (δ + 2 * a) := by rw [Real.rpow_add hs']; ring
    _ ≤ c' * ε ^ 2 * log s ^ N * s ^ d' :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs.le hgap) (by positivity)

/-- Compare the square of the norm of a complex wave with its absorption. -/
theorem uniform_of_gap (C R M N : ℝ) {B c' δ : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c') (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Icc 0 R, ∀ a d' : ℝ, δ + 2 * a ≤ d' →
      ∀ z : ℂ, ‖z‖ ≤ C * ε ^ 2 * log s ^ M * s ^ a →
      c' * ε ^ 2 * log s ^ N * s ^ d' ≤ z.im → B * ‖z‖ ^ 2 ≤ z.im := by
  filter_upwards [uniform_power C R M N hB hc hδ] with s hs
  intro ε hε a d' hgap z hu hd
  calc
    B * ‖z‖ ^ 2 ≤ B * (C * ε ^ 2 * log s ^ M * s ^ a) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hB
    _ ≤ _ := (hs ε hε a d' hgap).trans hd

/-- Intermediate-spin estimate for the actual variational rates, with arbitrary
logarithmic losses and an arbitrary nonnegative multiplier in front of the square. -/
theorem uniform_margin (C R M N : ℝ) {B c' : ℝ} (hB : 0 ≤ B) (hc : 0 < c') :
    ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Icc 0 R, ∀ lam : ℝ, ∀ z : ℂ,
      ‖z‖ ≤ C * ε ^ 2 * log s ^ M * s ^ (U lam - 1) →
      c' * ε ^ 2 * log s ^ N * s ^ (L lam - 1) ≤ z.im → B * ‖z‖ ^ 2 ≤ z.im := by
  filter_upwards [uniform_of_gap C R M N hB hc (show (0 : ℝ) < 19 / 1500 by norm_num)]
    with s hs
  intro ε hε lam
  exact hs ε hε (U lam - 1) (L lam - 1) (by linarith [gap lam])

/-- The quarter-disk slack used in the manuscript, with the explicit lower
factor `(log s)⁻¹`. The onset precedes the quantifiers over coupling and spin. -/
theorem uniform_quarter (C R M : ℝ) {c' : ℝ} (hc : 0 < c') :
    ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Icc 0 R, ∀ lam : ℝ, ∀ z : ℂ,
      ‖z‖ ≤ C * ε ^ 2 * log s ^ M * s ^ (U lam - 1) →
      c' * ε ^ 2 * (log s)⁻¹ * s ^ (L lam - 1) ≤ z.im → ‖z‖ ^ 2 ≤ z.im / 4 := by
  filter_upwards [uniform_margin C R M (-1) (show (0 : ℝ) ≤ 4 by norm_num) hc] with s hs
  intro ε hε lam z hu hl
  rw [← Real.rpow_neg_one] at hl
  linarith [hs ε hε lam z hu hl]

end Froissart.Rate
