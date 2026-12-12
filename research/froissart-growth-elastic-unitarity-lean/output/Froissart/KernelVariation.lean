module

public import Froissart.KernelShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common majorant for moving rapidities and varying exponents
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Froissart.Kernel

variable {p p' q q' h C d : ℝ}

theorem decay_nonneg (p d : ℝ) : 0 ≤ decay p d :=
  mul_nonneg (exp_pos _).le (k_nonneg _)

theorem cost_exp_mul (hp : 1 ≤ p) (hd : 0 ≤ d) :
    cost d * exp (-(p*d)) * d ≤ 27 := by
  have h₁ : 1 + d ≤ 3 * exp (d/3) := by linarith [Real.add_one_le_exp (d/3)]
  rw [cost,max_eq_right hd,mul_right_comm,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  calc
    _ ≤ (1+d)^3 := by nlinarith [sq_nonneg (1+d)]
    _ ≤ (3*exp (d/3))^3 := pow_le_pow_left₀ (by positivity) h₁ _
    _ = 27 * exp d := by
      rw [mul_pow, show exp (d/3)^3 = exp d by
        rw [← exp_nat_mul]; congr 1; push_cast; ring]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_mul_of_one_le_left hd hp))
      (by norm_num)

theorem cost_decay_mul (hp : 1 ≤ p) (hd : 0 ≤ d) :
    cost d * decay p d * d ≤ 27 * k d := by
  rw [decay,← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (cost_exp_mul hp hd) (k_nonneg _)

private theorem cost_change_ordered (hp : 1 ≤ p) (hpp : p ≤ p') (d : ℝ) :
    cost d * |decay p d - decay p' d| ≤ 27 * |p-p'| * k d := by
  rcases le_total d 0 with hd|hd
  · simp [decay,k_zero hd]
  have he : decay p' d = decay p d * exp (-((p'-p)*d)) := by
    rw [decay,decay,mul_right_comm,← exp_add]
    ring_nf
  have h₀ := decay_nonneg p d
  have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hpp) hd))
  have h₂ : 1 - exp (-((p'-p)*d)) ≤ (p'-p)*d := by
    linarith only [add_one_le_exp (-((p'-p)*d))]
  rw [he,← mul_one_sub,abs_mul,abs_of_nonneg h₀,abs_of_nonneg (sub_nonneg.mpr h₁),
    ← mul_assoc,abs_sub_comm p p',abs_of_nonneg (sub_nonneg.mpr hpp)]
  refine (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (cost_pos d).le h₀)).trans ?_
  exact (show cost d * decay p d * ((p'-p)*d) = cost d * decay p d * d * (p'-p)
    by ring).le.trans ((mul_le_mul_of_nonneg_right (cost_decay_mul hp hd)
    (sub_nonneg.mpr hpp)).trans_eq (by ring))

theorem cost_change (hp : 1 ≤ p) (hp' : 1 ≤ p') (d : ℝ) :
    cost d * |decay p d - decay p' d| ≤ 27 * |p-p'| * k d := by
  rcases le_total p p' with h|h
  · exact cost_change_ordered hp h d
  rw [abs_sub_comm,abs_sub_comm p p']
  exact cost_change_ordered hp' h d

/-- The regular factor is uniformly bounded even in the half where the
singular envelope is zero. -/
def factor (p q u v d : ℝ) := shape q u v d * decay p d

theorem ShapeBound.factor_norm (hc : ShapeBound C) (hp : 1 ≤ p)
    (hq : q ∈ Icc (0:ℝ) (1/2)) (u v d : ℝ) :
    cost d * |factor p q u v d| ≤ C * (4 * k d) := by
  rw [factor,abs_mul,abs_of_nonneg (decay_nonneg _ _),mul_left_comm]
  exact mul_le_mul (hc.size _ hq _ _ _) (cost_decay hp d)
    (mul_nonneg (cost_pos d).le (decay_nonneg _ _)) hc.pos.le

/-- This scalar majorant is independent of both integration variables. -/
def change (p p' q q' h : ℝ) := 27 * |p'-p| + 4 * (|q'-q| + h)

def modulus (p p' q q' h d : ℝ) := envelope h d + change p p' q q' h * k d

theorem change_nonneg (hh : 0 ≤ h) (p p' q q' : ℝ) : 0 ≤ change p p' q q' h := by
  unfold change
  positivity

theorem envelope_nonneg (hh : 0 ≤ h) (d : ℝ) : 0 ≤ envelope h d :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (k_nonneg _))

theorem modulus_nonneg (hh : 0 ≤ h) (p p' q q' d : ℝ) : 0 ≤ modulus p p' q q' h d :=
  add_nonneg (envelope_nonneg hh _) (mul_nonneg (change_nonneg hh _ _ _ _) (k_nonneg _))

theorem modulus_measurable (p p' q q' h : ℝ) : Measurable (modulus p p' q q' h) :=
  (envelope_measurable h).add (k_measurable.const_mul _)

theorem modulus_integrable (p p' q q' h : ℝ) : Integrable (modulus p p' q q' h) :=
  (envelope_integrable h).add (integrable_k.const_mul _)

theorem modulus_bound (hh : h ∈ Icc (0:ℝ) 1) (p p' q q' : ℝ) :
    (∫ d, modulus p p' q q' h d) ≤ 54 * (|p'-p| + |q'-q| + √h) := by
  unfold modulus
  rw [integral_add (envelope_integrable h) (integrable_k.const_mul _),
    integral_const_mul,integral_k]
  have hs : h ≤ √h := le_sqrt_of_sq_le (by nlinarith [hh.1,hh.2])
  unfold change
  linarith only [hs,envelope_bound hh,abs_nonneg (q'-q),sqrt_nonneg h]

theorem ShapeBound.factor_diff (hc : ShapeBound C)
    (hp : 1 ≤ p) (hp' : p' ∈ Icc (1:ℝ) 2)
    (hq : q ∈ Icc (0:ℝ) (1/2)) (hq' : q' ∈ Icc (0:ℝ) (1/2))
    (hh : 0 ≤ h) (u v d : ℝ) :
    cost d * |factor p' q' u v (d+h) - factor p q u v d| ≤ C * modulus p p' q q' h d := by
  have ht := hc.diff _ hq' _ hq u v (d+h) d
  rw [add_sub_cancel_left,abs_of_nonneg hh] at ht
  have ht₀ := hc.size _ hq' u v (d+h)
  have h₁ : cost d * |decay p' (d+h) - decay p d| ≤
      envelope h d + 27 * |p'-p| * k d := by
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (decay p' d) _) (cost_pos d).le).trans ?_
    rw [mul_add]
    exact add_le_add (cost_shift hp' hh d) (cost_change hp'.1 hp d)
  have h₂ := mul_le_mul ht₀ h₁
    (mul_nonneg (cost_pos _).le (abs_nonneg _)) hc.pos.le
  have h₃ := mul_le_mul ht (cost_decay hp d)
    (mul_nonneg (cost_pos _).le (decay_nonneg _ _))
    (mul_nonneg hc.pos.le (add_nonneg (abs_nonneg _) hh))
  unfold factor
  rw [show shape q' u v (d+h) * decay p' (d+h) - shape q u v d * decay p d =
    shape q' u v (d+h) * (decay p' (d+h) - decay p d) +
      (shape q' u v (d+h) - shape q u v d) * decay p d by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (cost_pos d).le).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (decay_nonneg _ _)]
  unfold modulus change
  linarith only [h₂,h₃]

end Froissart.Kernel
