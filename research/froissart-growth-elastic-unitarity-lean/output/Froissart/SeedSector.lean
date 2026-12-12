module

public import Froissart.SeedSectorCone
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sector for each fixed angular order n

At n = 0 the term P₀ vanishes. Remove it and re-index the absolute sum
before applying the positive comparison, so no estimate against P₀ and
no division by d are needed.
-/

@[expose] public section

noncomputable section

open Set

namespace Froissart.SeedSector

open Rate

def shifted (P : ℕ → ℝ → ℝ) (d b : ℝ) (A : ℂ) (j n : ℕ) (u : ℝ) : ℂ :=
  ∑' m : ℕ, coeff d b A j m * (P (n + m) u : ℂ)

def row (P : ℕ → ℝ → ℝ) (d b : ℝ) (A : ℂ) (n : ℕ) : ℝ → ℂ :=
  shifted P d b A 0 n

theorem row_factor (P : ℕ → ℝ → ℝ) (d b : ℝ) (A : ℂ) (n : ℕ) (u : ℝ) :
    row P d b A n u = phase d b * A *
      ∑' m : ℕ, step d ^ m / (m.factorial : ℂ) * (P (n + m) u : ℂ) := by
  rw [row, shifted, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [coeff, Nat.add_zero]
  ring

variable {P : ℕ → ℝ → ℝ} {d b B τ u : ℝ} {A : ℂ} {j n : ℕ}

theorem degree_le (n m : ℕ) : ((n + m : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ m := by
  rw [Nat.cast_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (succ_le_pow_two m) (by positivity))
  linarith only [show 0 ≤ (n : ℝ) * m by positivity]

theorem Modes.shifted_summable (h : Modes P B) (hs : Small d b) (hA : Allowed A)
    (j n : ℕ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    Summable (fun m : ℕ => coeff d b A j m * (P (n + m) u : ℂ)) := by
  have hB := h.nonneg
  have hg := (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2 * (1 / 50000)) (by norm_num)).mul_left
      (300 * ((n : ℝ) + 1) * B)
  apply hg.of_norm_bounded
  intro m
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht := ((h.positive (n + m)).bound hu).trans (mul_le_mul_of_nonneg_left (degree_le n m) hB)
  refine (mul_le_mul (hs.coeff_norm hA j m) ht (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem Modes.shifted_test (h : Modes P B) (hs : Small d b) (hA : Allowed A)
    (hj : j = 0 ∨ j = 1) (hn : 1 ≤ n) (hτ : |τ| ≤ 1 / 100) :
    PosLimit (3000 * ((n : ℝ) + 1) * B) (fun u => test τ (shifted P d b A j n u)) := by
  have hsum (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      HasSum (fun m : ℕ => test τ (coeff d b A j m) * P (n + m) u)
        (test τ (shifted P d b A j n u)) := by
    simpa only [shifted, test_mul_real] using
      test_hasSum τ (h.shifted_summable hs hA j n hu).hasSum
  refine (h.series (v := fun m => test τ (coeff d b A j m)) hn
    (hs.coeff_share hA hτ hj) hsum).mono ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [(hs.coeff_zero hA hτ hj).2]) (by positivity)) h.nonneg

theorem Modes.shifted_sector (h : Modes P B) (hs : Small d b) (hA : Allowed A)
    (hj : j = 0 ∨ j = 1) (hn : 1 ≤ n) :
    Sector (300000 * ((n : ℝ) + 1) * B) (shifted P d b A j n) := by
  have he := Sector.of_test (F := shifted P d b A j n)
    (fun _ hτ => h.shifted_test hs hA hj hn hτ)
  exact he.mono (le_of_eq (by ring))

/-- The row at index zero starts with m = 1, hence d/2 times
a shifted positive series with one extra anchor factor. -/
theorem Modes.row_zero (h : Modes P B) (hs : Small d b) (hA : A = 1 ∨ A = anchor)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    row P d b A 0 u = ((d / 2 : ℝ) : ℂ) * shifted P d b (A * anchor) 1 1 u := by
  rw [row, shifted, (h.shifted_summable hs (allowed hA) 0 0 hu).tsum_eq_zero_add]
  simp only [Nat.zero_add, h.zero u hu, Complex.ofReal_zero, mul_zero, zero_add]
  rw [shifted, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [coeff, Nat.add_zero, Nat.add_comm 1 m, pow_succ, step,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Both A = 1 and A = anchor. Before multiplication by i, real,
100 real + imaginary, and 100 real − imaginary belong to the cone. -/
theorem Modes.row_sector (h : Modes P B) (hs : Small d b) (hA : A = 1 ∨ A = anchor)
    (n : ℕ) : Sector (300000 * ((n : ℝ) + 1) * B) (row P d b A n) := by
  cases n with
  | zero =>
    have h₀ := (h.shifted_sector hs (allowed_shift hA) (Or.inr rfl : (1 : ℕ) = 0 ∨ 1 = 1)
      (le_refl 1)).mul (PosLimit.const (div_nonneg hs.nonneg (by norm_num : (0 : ℝ) ≤ 2)))
    refine (h₀.congr (G := row P d b A 0) (fun _ hu => (h.row_zero hs hA hu).symm)).mono ?_
    rw [Nat.cast_zero, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right hs.one h.nonneg]
  | succ n =>
    exact h.shifted_sector hs (allowed hA) (.inl rfl) (Nat.succ_pos n)

end Froissart.SeedSector
