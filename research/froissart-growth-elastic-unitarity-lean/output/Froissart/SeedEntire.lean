module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# Entire functions for the two sheets of a square root

The even coefficients of the exponential and the odd coefficients with
one power removed are power series in the square. The two sheets can
therefore be combined before any root is chosen, including at zero.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedEntire

open Complex Metric Set

/-- A factorial subsequence growing at least as quickly as n! supplies
an entire series. The argument uses the exponential majorant on each ball. -/
theorem differentiable_factorial_series (d : ℕ → ℕ) (hd : ∀ n, n ≤ d n) :
    Differentiable ℂ (fun z : ℂ => ∑' n : ℕ, z ^ n / ((d n).factorial : ℂ)) := by
  intro z
  let R := ‖z‖ + 1
  have hz : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    exact lt_add_one _
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) :
      ‖w ^ n / ((d n).factorial : ℂ)‖ ≤ R ^ n / (n.factorial : ℝ) := by
    rw [mem_ball, dist_zero_right] at hw
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div₀ (pow_nonneg ((norm_nonneg _).trans hw.le) _)
      (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_le.mpr (Nat.factorial_le (hd n)))
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n : ℕ => fun w : ℂ => w ^ n / ((d n).factorial : ℂ))
    (Real.summable_pow_div_factorial R) (fun _ => by fun_prop) isOpen_ball hb
  exact h.differentiableAt (isOpen_ball.mem_nhds hz)

/-- The entire function with value cosh q at q². -/
def coshRoot (z : ℂ) : ℂ := ∑' n : ℕ, z ^ n / ((2 * n).factorial : ℂ)

/-- The entire continuation of sinh(q)/q as a function of q². -/
def sinhcRoot (z : ℂ) : ℂ := ∑' n : ℕ, z ^ n / ((2 * n + 1).factorial : ℂ)

@[fun_prop] theorem coshRoot_differentiable : Differentiable ℂ coshRoot :=
  differentiable_factorial_series (fun n => 2 * n) (by intro n; omega)

@[fun_prop] theorem sinhcRoot_differentiable : Differentiable ℂ sinhcRoot :=
  differentiable_factorial_series (fun n => 2 * n + 1) (by intro n; omega)

@[fun_prop] theorem coshRoot_analyticAt (z : ℂ) : AnalyticAt ℂ coshRoot z :=
  coshRoot_differentiable.analyticAt z

@[fun_prop] theorem sinhcRoot_analyticAt (z : ℂ) : AnalyticAt ℂ sinhcRoot z :=
  sinhcRoot_differentiable.analyticAt z

theorem coshRoot_sq (q : ℂ) : coshRoot (q ^ 2) = cosh q := by
  rw [coshRoot, cosh_eq_tsum]
  exact tsum_congr fun n => by rw [pow_mul]

theorem sinhcRoot_sq (q : ℂ) : q * sinhcRoot (q ^ 2) = sinh q := by
  rw [sinhcRoot, ← tsum_mul_left, sinh_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [pow_succ q (2 * n), pow_mul q 2 n]
  ring

@[simp] theorem coshRoot_zero : coshRoot 0 = 1 := by
  simpa using coshRoot_sq 0

@[simp] theorem sinhcRoot_zero : sinhcRoot 0 = 1 := by
  unfold sinhcRoot
  refine (tsum_eq_single 0 ?_).trans ?_
  · intro n hn
    rw [zero_pow hn, zero_div]
  · norm_num

theorem coshRoot_star (z : ℂ) : coshRoot (star z) = star (coshRoot z) := by
  simp only [coshRoot, Complex.star_def, Complex.conj_tsum, map_div₀, map_pow, map_natCast]

theorem sinhcRoot_star (z : ℂ) : sinhcRoot (star z) = star (sinhcRoot z) := by
  simp only [sinhcRoot, Complex.star_def, Complex.conj_tsum, map_div₀, map_pow, map_natCast]

/-- Half the sum of the two trajectory exponentials. -/
def center (S z : ℂ) : ℂ := exp (-S) * coshRoot (z / (2 * S) ^ 2)

/-- The regular coefficient of the odd part, before multiplying by q. -/
def slope (S z : ℂ) : ℂ := exp (-S) / (2 * S) * sinhcRoot (z / (2 * S) ^ 2)

/-- The divided exponential difference in the even variable z. -/
def expDiv (U V w z : ℂ) : ℂ :=
  2 * w * V * exp (w * U) * sinhcRoot (z * (w * V) ^ 2)

@[simp] theorem center_zero (S : ℂ) : center S 0 = exp (-S) := by simp [center]

@[simp] theorem slope_zero (S : ℂ) : slope S 0 = exp (-S) / (2 * S) := by simp [slope]

@[simp] theorem expDiv_zero (U V w : ℂ) : expDiv U V w 0 = 2 * w * V * exp (w * U) := by
  simp [expDiv]

private theorem star_cexp (z : ℂ) : star (exp z) = exp (star z) := (exp_conj z).symm

theorem center_star (S z : ℂ) : center (star S) (star z) = star (center S z) := by
  simp only [center, star_mul', star_div₀, star_pow, star_neg, star_ofNat,
    ← coshRoot_star, star_cexp]

theorem slope_star (S z : ℂ) : slope (star S) (star z) = star (slope S z) := by
  simp only [slope, star_mul', star_div₀, star_pow, star_neg, star_ofNat,
    ← sinhcRoot_star, star_cexp]

theorem expDiv_star (U V w z : ℂ) :
    expDiv (star U) (star V) (star w) (star z) = star (expDiv U V w z) := by
  simp only [expDiv, star_mul', star_pow, star_ofNat, ← sinhcRoot_star, star_cexp]

variable {q z : ℂ}

/-- The identity involves no cancellation of q or S. -/
theorem exp_neg_sub (S : ℂ) (hq : q ^ 2 = z) :
    exp (-(S - q / (2 * S))) = center S z + q * slope S z := by
  let t := q / (2 * S)
  have ht : t ^ 2 = z / (2 * S) ^ 2 := by unfold t; rw [div_pow, hq]
  calc
    _ = exp (-S) * exp t := by
      rw [show -(S - q / (2 * S)) = -S + t by unfold t; ring, exp_add]
    _ = exp (-S) * (coshRoot (t ^ 2) + t * sinhcRoot (t ^ 2)) := by
      rw [coshRoot_sq, sinhcRoot_sq, cosh_add_sinh]
    _ = _ := by
      rw [ht]
      dsimp only [t, center, slope]
      ring

theorem exp_neg_add (S : ℂ) (hq : q ^ 2 = z) :
    exp (-(S + q / (2 * S))) = center S z - q * slope S z := by
  have h := exp_neg_sub S (q := -q) (z := z) (by rw [neg_sq, hq])
  rw [neg_div, sub_neg_eq_add, neg_mul, ← sub_eq_add_neg] at h
  exact h

theorem mul_expDiv (U V w : ℂ) (hq : q ^ 2 = z) :
    q * expDiv U V w z = exp (w * (U + q * V)) - exp (w * (U - q * V)) := by
  let t := q * (w * V)
  have ht : t ^ 2 = z * (w * V) ^ 2 := by unfold t; rw [mul_pow, hq]
  rw [show w * (U + q * V) = w * U + t by unfold t; ring,
    show w * (U - q * V) = w * U + -t by unfold t; ring,
    exp_add, exp_add, ← mul_sub, ← two_sinh, ← sinhcRoot_sq, ht]
  dsimp only [t, expDiv]
  ring

/-- Away from zero the continuation is the ordinary divided difference. -/
theorem expDiv_eq_div (U V w : ℂ) (hq : q ^ 2 = z) (hne : q ≠ 0) :
    expDiv U V w z = (exp (w * (U + q * V)) - exp (w * (U - q * V))) / q := by
  rw [← mul_expDiv U V w hq, mul_div_cancel_left₀ _ hne]

section Composition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {S Z U V W : E → ℂ}

/-- Analytic composition with varying sheet center and squared parameter. -/
theorem center_analyticAt (hS : AnalyticAt ℂ S x) (hZ : AnalyticAt ℂ Z x) (hne : S x ≠ 0) :
    AnalyticAt ℂ (fun y => center (S y) (Z y)) x := by
  have hd : AnalyticAt ℂ (fun y => 2 * S y) x := (analyticAt_const (v := (2 : ℂ))).mul hS
  have ha := hZ.div (hd.pow 2) (pow_ne_zero 2 (mul_ne_zero two_ne_zero hne))
  exact hS.neg.cexp.mul ((coshRoot_analyticAt _).comp ha)

theorem slope_analyticAt (hS : AnalyticAt ℂ S x) (hZ : AnalyticAt ℂ Z x) (hne : S x ≠ 0) :
    AnalyticAt ℂ (fun y => slope (S y) (Z y)) x := by
  have hd : AnalyticAt ℂ (fun y => 2 * S y) x := (analyticAt_const (v := (2 : ℂ))).mul hS
  have ha := hZ.div (hd.pow 2) (pow_ne_zero 2 (mul_ne_zero two_ne_zero hne))
  have hb : AnalyticAt ℂ (fun y => exp (-S y) / (2*S y)) x := by
    simp_rw [div_eq_mul_inv]
    exact hS.neg.cexp.mul (hd.inv (mul_ne_zero two_ne_zero hne))
  exact hb.mul
    ((sinhcRoot_analyticAt _).comp ha)

theorem expDiv_analyticAt (hU : AnalyticAt ℂ U x) (hV : AnalyticAt ℂ V x)
    (hW : AnalyticAt ℂ W x) (hZ : AnalyticAt ℂ Z x) :
    AnalyticAt ℂ (fun y => expDiv (U y) (V y) (W y) (Z y)) x := by
  have ha := hZ.mul ((hW.mul hV).pow 2)
  have hb := (((analyticAt_const (v := (2 : ℂ))).mul hW).mul hV).mul (hW.mul hU).cexp
  exact hb.mul ((sinhcRoot_analyticAt _).comp ha)

theorem center_differentiableAt (hS : DifferentiableAt ℂ S x) (hZ : DifferentiableAt ℂ Z x)
    (hne : S x ≠ 0) : DifferentiableAt ℂ (fun y => center (S y) (Z y)) x := by
  have hd := hS.const_mul (2 : ℂ)
  have ha : DifferentiableAt ℂ (fun y => Z y / (2*S y)^2) x := by
    simp_rw [div_eq_mul_inv]
    exact hZ.mul ((hd.pow 2).inv (pow_ne_zero 2 (mul_ne_zero two_ne_zero hne)))
  exact hS.neg.cexp.mul ((coshRoot_differentiable _).comp x ha)

theorem slope_differentiableAt (hS : DifferentiableAt ℂ S x) (hZ : DifferentiableAt ℂ Z x)
    (hne : S x ≠ 0) : DifferentiableAt ℂ (fun y => slope (S y) (Z y)) x := by
  have hd := hS.const_mul (2 : ℂ)
  have ha : DifferentiableAt ℂ (fun y => Z y / (2*S y)^2) x := by
    simp_rw [div_eq_mul_inv]
    exact hZ.mul ((hd.pow 2).inv (pow_ne_zero 2 (mul_ne_zero two_ne_zero hne)))
  have hb : DifferentiableAt ℂ (fun y => exp (-S y) / (2*S y)) x := by
    simp_rw [div_eq_mul_inv]
    exact hS.neg.cexp.mul (hd.inv (mul_ne_zero two_ne_zero hne))
  exact hb.mul
    ((sinhcRoot_differentiable _).comp x ha)

theorem expDiv_differentiableAt (hU : DifferentiableAt ℂ U x) (hV : DifferentiableAt ℂ V x)
    (hW : DifferentiableAt ℂ W x) (hZ : DifferentiableAt ℂ Z x) :
    DifferentiableAt ℂ (fun y => expDiv (U y) (V y) (W y) (Z y)) x := by
  have ha := hZ.mul ((hW.mul hV).pow 2)
  have hb := ((hW.const_mul (2 : ℂ)).mul hV).mul (hW.mul hU).cexp
  exact hb.mul ((sinhcRoot_differentiable _).comp x ha)

end Composition

end Froissart.SeedEntire
