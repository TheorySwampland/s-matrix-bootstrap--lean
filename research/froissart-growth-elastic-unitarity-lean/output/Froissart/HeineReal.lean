module

public import Froissart.Heine
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Linarith

/-! # Real form of Heine's integral at every nonnegative integer degree -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Froissart

/-- Radial coordinate in the hyperboloid model. -/
def radial (x : ℝ) : ℝ := √(x ^ 2 - 1)

def heineBase (x u : ℝ) : ℝ := x + radial x * Real.cosh u

def heinePower (n : ℕ) (x u : ℝ) : ℝ := ((heineBase x u) ^ (n + 1))⁻¹

/-- The real kernel for the Froissart–Gribov integral. The argument is always greater than one. -/
def qLeg (n : ℕ) (x : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), heinePower n x u

variable {x : ℝ}

theorem radial_pos (hx : 1 < x) : 0 < radial x :=
  Real.sqrt_pos.2 (by nlinarith)

theorem radial_sq (hx : 1 < x) : radial x ^ 2 = x ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith)

theorem heineBase_pos (hx : 1 < x) (u : ℝ) : 0 < heineBase x u :=
  add_pos (by linarith) (mul_pos (radial_pos hx) (Real.cosh_pos _))

theorem heinePower_pos (n : ℕ) (hx : 1 < x) (u : ℝ) : 0 < heinePower n x u :=
  inv_pos.mpr (pow_pos (heineBase_pos hx u) _)

theorem heinePower_coe (n : ℕ) (x u : ℝ) :
    (heinePower n x u : ℂ) =
      ((x + √(x ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-((n : ℂ) + 1)) := by
  rw [Complex.cpow_neg, ← Nat.cast_succ, Complex.cpow_natCast]
  exact (Complex.ofReal_inv _).trans (congrArg Inv.inv (Complex.ofReal_pow _ _))

theorem qLeg_coe (n : ℕ) (x : ℝ) :
    (qLeg n x : ℂ) = Complex.legendreQ n x := by
  rw [qLeg, Complex.legendreQ_def, ← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => heinePower_coe n x u)

theorem integrableOn_heinePower (n : ℕ) (hx : 1 < x) :
    IntegrableOn (heinePower n x) (Ioi 0) := by
  have h := Complex.integrableOn_legendreQ_integrand (ν := n) (by simp only [Complex.natCast_re]; exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n)) hx
  simp_rw [← heinePower_coe] at h
  exact (show Integrable _ _ from h).re

theorem qLeg_pos (n : ℕ) (hx : 1 < x) : 0 < qLeg n x := by
  have hs : Function.support (heinePower n x) = univ := by
    ext u
    simp [Function.mem_support, (heinePower_pos n hx u).ne']
  rw [qLeg, integral_pos_iff_support_of_nonneg (fun u => (heinePower_pos n hx u).le)
    (integrableOn_heinePower n hx), hs, Measure.restrict_apply_univ]
  exact isOpen_Ioi.measure_pos _ nonempty_Ioi

theorem integral_heinePower (n : ℕ) (x : ℝ) :
    (∫ u, heinePower n x u) = 2 * qLeg n x := by
  simpa only [qLeg, heinePower, heineBase, Real.cosh_abs] using
    (integral_comp_abs (f := heinePower n x))

theorem integrable_heinePower (n : ℕ) (hx : 1 < x) :
    Integrable (heinePower n x) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_heinePower]
  exact (mul_pos two_pos (qLeg_pos n hx)).ne'

theorem qLeg_zero (hx : 1 < x) :
    qLeg 0 x = Real.log ((x + 1) / (x - 1)) / 2 := by
  apply Complex.ofReal_injective
  rw [qLeg_coe, Nat.cast_zero, Complex.legendreQ_zero hx]

theorem qLeg_one (hx : 1 < x) :
    qLeg 1 x = x * qLeg 0 x - 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, qLeg_coe,
    qLeg_coe, Nat.cast_one, Nat.cast_zero, Complex.legendreQ_one hx]

theorem qLeg_recurrence (n : ℕ) (hx : 1 < x) :
    ((n : ℝ) + 2) * qLeg (n + 2) x =
      (2 * n + 3) * x * qLeg (n + 1) x - (n + 1) * qLeg n x := by
  have h := Complex.add_one_mul_legendreQ_add_one (ν := (n : ℂ) + 1) (by simp; positivity) hx
  rw [add_sub_cancel_right] at h
  apply Complex.ofReal_injective
  push_cast
  simp only [qLeg_coe, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  convert h using 1 <;> ring_nf

end Froissart
