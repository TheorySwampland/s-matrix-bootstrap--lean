module

public import Froissart.RateClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive angular approximants for a square-root difference

The small solution of 2 R d = q u + d² is obtained by a polynomial
iteration on the whole interval. The radius is the value at u = 1.
The same iterates give the transfer damping factor by geometric closure.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Froissart.SeedLog

open Rate

variable {a q : ℝ}

private def gapIter (a q : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, u => (2 * √(a + q))⁻¹ * (q * u + gapIter a q n u ^ 2)

private theorem gapIter_positive (hq : 0 ≤ q) (a : ℝ) (n : ℕ) :
    PosExpansion (gapIter a q n) := by
  induction n with
  | zero => exact PosExpansion.const le_rfl
  | succ n ih =>
    exact ((PosExpansion.id.smul hq).add (ih.pow 2)).smul
      (by positivity : (0 : ℝ) ≤ (2 * √(a + q))⁻¹)

/-- Nonnegative finite Legendre mixtures approximate the square-root
deficit for every q ≥ 0, including the constant zero case. -/
theorem sqrtGap_posLimit (ha : 0 < a) (hq : 0 ≤ q) :
    PosLimit (√(a + q) - √a) (fun u => √(a + q) - √(a + q - q * u)) := by
  let R := √(a + q)
  let C := R - √a
  let d := fun u => R - √(a + q - q * u)
  have hR : 0 < R := sqrt_pos.mpr (by linarith)
  have hR₂ : R ^ 2 = a + q := sq_sqrt (by linarith)
  have hC : 0 ≤ C := sub_nonneg.mpr (sqrt_le_sqrt (le_add_of_nonneg_right hq))
  have hC' : C < R := sub_lt_self _ (sqrt_pos.mpr ha)
  have hden : 0 < 2 * R := by positivity
  have hC₂ : q + C ^ 2 = C * (2 * R) := by
    unfold C
    linarith only [hR₂, sq_sqrt ha.le]
  have hrec (n : ℕ) (u : ℝ) :
      gapIter a q (n + 1) u = (q * u + gapIter a q n u ^ 2) / (2 * R) := by
    rw [gapIter, inv_mul_eq_div]
  have hqu (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : |q * u| ≤ q := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_of_le_one_right hq (abs_le.mpr hu)
  have hbound (n : ℕ) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      |gapIter a q n u| ≤ C := by
    induction n with
    | zero => rwa [gapIter, abs_zero]
    | succ n ih =>
      rw [hrec, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      refine (abs_add_le _ _).trans ((add_le_add (hqu u hu) ?_).trans_eq hC₂)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ih 2
  refine ⟨hC, gapIter a q, gapIter_positive hq a, hbound, ?_⟩
  intro u hu
  change Tendsto (fun n => gapIter a q n u) atTop (𝓝 (d u))
  have hu' : a ≤ a + q - q * u := by linarith [(le_abs_self _).trans (hqu u hu)]
  have hv := sq_sqrt (ha.le.trans hu')
  have hfix : 2 * R * d u = q * u + d u ^ 2 := by
    unfold d
    linarith only [hR₂, hv]
  have hd : |d u| ≤ C := by
    have hp : 0 < R + √(a + q - q * u) := by positivity
    have hx : d u * (R + √(a + q - q * u)) = q * u := by
      unfold d
      linarith only [hR₂, hv]
    have hy : C * (R + √a) = q := by
      unfold C
      linarith only [hR₂, sq_sqrt ha.le]
    refine le_of_mul_le_mul_right ?_ hp
    calc
      _ = |d u * (R + √(a + q - q * u))| := by rw [abs_mul, abs_of_pos hp]
      _ ≤ q := by rw [hx]; exact hqu u hu
      _ = C * (R + √a) := hy.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (sqrt_le_sqrt hu')) hC
  have herr (n : ℕ) : |gapIter a q n u - d u| ≤ (C / R) ^ n * C := by
    induction n with
    | zero => simpa only [gapIter, zero_sub, abs_neg, pow_zero, one_mul] using hd
    | succ n ih =>
      have hx : gapIter a q (n + 1) u - d u =
          (gapIter a q n u - d u) * (gapIter a q n u + d u) / (2 * R) := by
        rw [hrec, div_sub' hden.ne', hfix]
        ring
      have hy : |gapIter a q n u + d u| ≤ 2 * C := by
        rw [two_mul]
        exact (abs_add_le _ _).trans (add_le_add (hbound n u hu) hd)
      rw [hx, abs_div, abs_mul, abs_of_pos hden]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul ih hy (abs_nonneg _) (by positivity)) hden.le).trans_eq ?_
      rw [pow_succ]
      field_simp
      <;> ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hC hR.le) ((div_lt_one hR).mpr hC')).mul_const C
  rw [zero_mul] at hlim
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hlim
  intro n
  rw [Real.dist_eq]
  exact herr n

/-- The positive damping factor can use a threshold independent of the
two branch points of L. -/
theorem beta_posLimit_of_pos (ha : 0 < a) (hq : 0 ≤ q) (M : ℕ) :
    ∃ C : ℝ, PosLimit C (fun u : ℝ => (2 * √a / (√a + √(a + q - q * u))) ^ (2 * M)) := by
  let R := √a + √(a + q)
  have hR : 0 < R := by unfold R; positivity
  have hd := (PosLimit.const (inv_pos.mpr hR).le).mul (sqrtGap_posLimit ha hq)
  have hc : R⁻¹ * (√(a + q) - √a) < 1 := by
    rw [inv_mul_eq_div, div_lt_one hR]
    unfold R
    linarith [sqrt_pos.mpr ha]
  have hp := ((PosLimit.const (show 0 ≤ 2 * √a / R by positivity)).mul (hd.geom hc)).pow (2 * M)
  refine ⟨_, hp.congr ?_⟩
  intro u _
  have he : R * (1 - R⁻¹ * (√(a + q) - √(a + q - q * u))) =
      √a + √(a + q - q * u) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    unfold R
    ring
  change (2 * √a / R * (1 - R⁻¹ * (√(a + q) - √(a + q - q * u)))⁻¹) ^ (2 * M) = _
  rw [div_eq_mul_inv, mul_assoc (2 * √a), ← mul_inv, he, ← div_eq_mul_inv]

theorem beta_posLimit (hq : 0 ≤ q) (M : ℕ) :
    ∃ C : ℝ, PosLimit C (fun u : ℝ =>
      (2 * √19 / (√19 + √(19 + q - q * u))) ^ (2 * M)) :=
  beta_posLimit_of_pos (by norm_num) hq M

end Froissart.SeedLog
