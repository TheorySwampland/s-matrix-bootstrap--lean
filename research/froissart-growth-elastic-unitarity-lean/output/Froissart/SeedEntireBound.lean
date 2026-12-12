module

public import Froissart.SeedEntire
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for exponential divided differences through the coinciding roots

The integral of cosh on a straight segment gives the normalized odd part
without dividing by a small parameter. Its exponential bound uses only the
real part of the argument. In particular it is uniform on the imaginary axis.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedEntire

open Complex Set MeasureTheory
open scoped Interval

/-- Integral representation, including q = 0. -/
theorem sinhcRoot_integral (q : ℂ) :
    sinhcRoot (q ^ 2) = ∫ t in (0 : ℝ)..1, cosh ((t : ℂ) * q) := by
  by_cases hq : q = 0
  · subst q
    simp
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => sinh ((x : ℂ) * q))
      (cosh ((t : ℂ) * q) * q) t := by
    simpa only [one_mul] using (((hasDerivAt_id' (t : ℂ)).mul_const q).csinh).comp_ofReal
  have hc : Continuous (fun t : ℝ => cosh ((t : ℂ) * q) * q) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => sinh ((t : ℂ) * q)) (f' := fun t : ℝ => cosh ((t : ℂ) * q) * q)
    (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const, ofReal_one, one_mul, ofReal_zero,
    zero_mul, sinh_zero, sub_zero] at hi
  apply mul_right_cancel₀ hq
  rw [mul_comm (sinhcRoot _), sinhcRoot_sq, hi]

theorem norm_cosh_le (q : ℂ) : ‖cosh q‖ ≤ Real.exp |q.re| := by
  have h := norm_add_le (exp q) (exp (-q))
  rw [← two_cosh, norm_mul, norm_ofNat, Complex.norm_exp, Complex.norm_exp, neg_re] at h
  linarith only [h, Real.exp_le_exp.mpr (le_abs_self q.re),
    Real.exp_le_exp.mpr (neg_le_abs q.re)]

theorem norm_coshRoot_sq_le (q : ℂ) : ‖coshRoot (q ^ 2)‖ ≤ Real.exp |q.re| := by
  rw [coshRoot_sq]
  exact norm_cosh_le q

theorem norm_sinhcRoot_sq_le (q : ℂ) : ‖sinhcRoot (q ^ 2)‖ ≤ Real.exp |q.re| := by
  have hb (t : ℝ) (ht : t ∈ Ι (0 : ℝ) 1) : ‖cosh ((t : ℂ) * q)‖ ≤ Real.exp |q.re| := by
    rw [uIoc_of_le zero_le_one] at ht
    refine (norm_cosh_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  rw [sinhcRoot_integral]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

variable {q z S U V w : ℂ}

theorem norm_center_le (S : ℂ) (hq : q ^ 2 = z) :
    ‖center S z‖ ≤ Real.exp (-S.re + |(q / (2 * S)).re|) := by
  rw [center, ← hq, ← div_pow, norm_mul, Complex.norm_exp, neg_re, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (norm_coshRoot_sq_le _) (Real.exp_pos _).le

theorem norm_slope_le (S : ℂ) (hq : q ^ 2 = z) :
    ‖slope S z‖ ≤ Real.exp (-S.re + |(q / (2 * S)).re|) / (2 * ‖S‖) := by
  rw [slope, ← hq, ← div_pow, norm_mul, norm_div, norm_mul, norm_ofNat, Complex.norm_exp,
    neg_re, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (norm_sinhcRoot_sq_le _) (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div]

/-- When the two roots have nonnegative real parts, the bounds are
independent of their separation. -/
theorem norm_center_slope_of_roots (hq : q ^ 2 = z)
    (hp : 0 ≤ (S - q / (2 * S)).re) (hm : 0 ≤ (S + q / (2 * S)).re) :
    ‖center S z‖ ≤ 1 ∧ ‖slope S z‖ ≤ 1 / (2 * ‖S‖) := by
  rw [sub_re] at hp
  rw [add_re] at hm
  have ha : |(q / (2 * S)).re| ≤ S.re := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : Real.exp (-S.re + |(q / (2 * S)).re|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨(norm_center_le S hq).trans he,
    (norm_slope_le S hq).trans (div_le_div_of_nonneg_right he (by positivity))⟩

/-- No factor 1/|q| occurs, even when the two exponentials coincide. -/
theorem norm_expDiv_le (U V w : ℂ) (hq : q ^ 2 = z) :
    ‖expDiv U V w z‖ ≤ 2 * ‖w‖ * ‖V‖ *
      Real.exp ((w * U).re + |(q * (w * V)).re|) := by
  have ht : z * (w * V) ^ 2 = (q * (w * V)) ^ 2 := by rw [mul_pow q, hq]
  rw [expDiv, ht]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (norm_sinhcRoot_sq_le _) (by positivity)).trans_eq ?_
  rw [Real.exp_add, mul_assoc (2 * ‖w‖ * ‖V‖)]

/-- A common upper bound on the real parts at the two endpoints suffices. -/
theorem norm_expDiv_of_re (hq : q ^ 2 = z) {B : ℝ}
    (hp : (w * (U + q * V)).re ≤ B) (hm : (w * (U - q * V)).re ≤ B) :
    ‖expDiv U V w z‖ ≤ 2 * ‖w‖ * ‖V‖ * Real.exp B := by
  rw [show w * (U + q * V) = w * U + q * (w * V) by ring, add_re] at hp
  rw [show w * (U - q * V) = w * U - q * (w * V) by ring, sub_re] at hm
  have ha : |(q * (w * V)).re| ≤ B - (w * U).re :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact (norm_expDiv_le U V w hq).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [ha])) (by positivity))

/-- Disk version for bounded trajectory values on the two sheets. -/
theorem norm_expDiv_of_norm (w : ℂ) (hq : q ^ 2 = z) {A : ℝ}
    (hp : ‖U + q * V‖ ≤ A) (hm : ‖U - q * V‖ ≤ A) :
    ‖expDiv U V w z‖ ≤ 2 * ‖w‖ * ‖V‖ * Real.exp (‖w‖ * A) := by
  have he (v : ℂ) (hv : ‖v‖ ≤ A) : (w * v).re ≤ ‖w‖ * A := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  exact norm_expDiv_of_re hq (he _ hp) (he _ hm)

end Froissart.SeedEntire
