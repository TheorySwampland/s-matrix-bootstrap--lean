module

public import Froissart.SeedDamping
public import Froissart.SeedTrajectory

/-!
# Damping estimates on the continued two-sheet trajectory

The two lips give the same value wherever q has zero real part. We retain
the sign of q and bound both choices of square root with one constant.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedDamping

open SeedLevy SeedTrajectory SeedSheet Set
open scoped Real

variable {q z H : ℂ}

theorem value_eq_trajectory (b : Bool) (hq : q ^ 2 = z) (hr : q.re < a) :
    value b z q = trajectory g a q := by
  rw [value_eq_sqrt b hq hr, trajectory, W_zero a_pos.le] <;> rfl

theorem iw_im (hr : q.re = 0) : iw q.im = q := by
  rw [iw, mul_comm]
  simpa only [hr, Complex.ofReal_zero, zero_add] using Complex.re_add_im q

theorem norm_eq_im (hr : q.re = 0) : ‖q‖ = |q.im| := by
  simpa only [iw_im hr] using norm_iw q.im

theorem value_eq_iw (b : Bool) (hq : q ^ 2 = z) (hr : q.re = 0) :
    value b z q = trajectory g a (iw q.im) := by
  rw [iw_im hr]
  exact value_eq_trajectory b hq (hr.trans_lt a_pos)

theorem value_re_le (b : Bool) (hq : q ^ 2 = z) (hr : q.re = 0) :
    (value b z q).re ≤ 0 := by
  rw [value_eq_iw b hq hr]
  exact re_le a_pos.le g_pos.le _

theorem exists_value_lower :
    ∃ c > 0, ∀ (b : Bool) {q z : ℂ}, q ^ 2 = z → q.re = 0 →
      c * min ‖q‖ 1 ≤ ‖value b z q‖ := by
  obtain ⟨c, hc, h⟩ := exists_lower a_pos g_pos
  refine ⟨c, hc, ?_⟩
  intro b q z hq hr
  rw [value_eq_iw b hq hr, norm_eq_im hr]
  exact h q.im

theorem exists_value_product_lower :
    ∃ c > 0, ∀ (b : Bool) {q z : ℂ}, q ^ 2 = z → q.re = 0 → ∀ H : ℂ,
      c * min ‖q‖ 1 * ‖H‖ ≤ ‖value b z q * H / 2‖ := by
  obtain ⟨c, hc, h⟩ := exists_product_lower a_pos g_pos
  refine ⟨c, hc, ?_⟩
  intro b q z hq hr H
  rw [value_eq_iw b hq hr, norm_eq_im hr]
  exact (h q.im H).1

theorem value_product_re_le (b : Bool) (hq : q ^ 2 = z) (hr : q.re = 0)
    (hH : 0 ≤ H.re) (hπ : |H.im| ≤ π) :
    (value b z q * H / 2).re ≤ g * π := by
  rw [value_eq_iw b hq hr]
  exact product_re_le a_pos.le g_pos.le _ hH hπ

theorem param_re_le (b : Bool) (hq : q ^ 2 = z) (hr : q.re = 0)
    (hH : 0 ≤ H.re) (hπ : |H.im| ≤ π) {l : ℝ} (hl : l ∈ Icc 1 2) :
    (param b z q l * H / 2).re ≤ 2 * g * π := by
  rw [param, value_eq_iw b hq hr]
  exact scaled_re_le a_pos.le g_pos.le _ hH hπ hl

theorem param_exp_le (b : Bool) (hq : q ^ 2 = z) (hr : q.re = 0)
    (hH : 0 ≤ H.re) (hπ : |H.im| ≤ π) {l : ℝ} (hl : l ∈ Icc 1 2) :
    ‖Complex.exp (param b z q l * H / 2)‖ ≤ Real.exp (2 * g * π) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  exact param_re_le b hq hr hH hπ hl

theorem iw_sqrt_sq {y : ℝ} (hy : 0 ≤ y) :
    (Complex.I * (√y : ℂ)) ^ 2 = -(y : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hy, neg_one_mul]

theorem exists_physical_lower :
    ∃ c > 0, ∀ (b : Bool) (y : ℝ), 0 ≤ y → ∀ H : ℂ,
      c * min (√y) 1 * ‖H‖ ≤
        ‖value b (-(y : ℂ)) (Complex.I * (√y : ℂ)) * H / 2‖ ∧
      c * min (√y) 1 * ‖H‖ ≤
        ‖value b (-(y : ℂ)) (-(Complex.I * (√y : ℂ))) * H / 2‖ := by
  obtain ⟨c, hc, h⟩ := exists_product_lower a_pos g_pos
  refine ⟨c, hc, ?_⟩
  intro b y hy H
  have hq := iw_sqrt_sq hy
  have h₁ : (Complex.I * (√y : ℂ)).re < a := by simpa using a_pos
  have h₂ : (-(Complex.I * (√y : ℂ))).re < a := by simpa using a_pos
  rw [value_eq_trajectory b hq h₁,
    value_eq_trajectory b ((neg_sq _).trans hq) h₂]
  simpa only [iw, abs_of_nonneg (Real.sqrt_nonneg y)] using h (√y) H

end Froissart.SeedDamping
