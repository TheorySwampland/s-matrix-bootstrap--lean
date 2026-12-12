module

public import Froissart.KernelVariation
public import Froissart.Profile
public import Froissart.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Threshold-centered rapidities

The physical output y equals transfer x (log(y/4)+offset x (log(y/4))).
The physical inputs use transfer x u at positive u. The large translation
delay x is retained separately from both bounded coordinate adjustments.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Froissart.Kernel

def ratio (x : ℝ) : ℝ := (√x-2)/(√x+2)

def delay (x : ℝ) : ℝ := -log (ratio x)

def transfer (x u : ℝ) := (x-4)/2 * (cosh (delay x + u) - 1)

def jac (x u : ℝ) := (x-4)/2 * sinh (delay x + u)

def shift (x u : ℝ) := 2 * (log (1-ratio x*clip u) - log (1-ratio x))

def offset (x z : ℝ) := 2 * (log (2 + √(4 + (x-4)*clip z)) - log (2+√x))

def remaining (x z : ℝ) := z + offset x z - delay x

variable {x u z : ℝ}

theorem ratio_lt (x : ℝ) : ratio x < 1 :=
  (div_lt_one (by positivity : 0 < √x+2)).mpr (by linarith)

theorem ratio_pos (hx : 4 < x) : 0 < ratio x := by
  have h : 2 < √x := lt_sqrt_of_sq_lt (by linarith)
  exact div_pos (sub_pos.mpr h) (by positivity)

theorem ratio_mem (hx : x ∈ Icc (4:ℝ) (35/2)) : ratio x ∈ Icc (0:ℝ) (1/2) := by
  have h : 2 ≤ √x := le_sqrt_of_sq_le (by linarith [hx.1])
  have h' : √x ≤ 6 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [hx.2]⟩
  exact ⟨div_nonneg (sub_nonneg.mpr h) (by positivity),
    (div_le_iff₀ (by positivity : 0 < √x+2)).mpr (by linarith)⟩

theorem ratio_mul (hx : 4 ≤ x) : (2+√x)^2 * ratio x = x-4 := by
  unfold ratio
  rw [add_comm (√x) 2]
  field_simp
  nlinarith [sq_sqrt (by linarith : 0 ≤ x)]

theorem ratio_one (x : ℝ) : 1-ratio x = 4/(2+√x) := by
  unfold ratio
  rw [add_comm (√x) 2]
  field_simp
  ring

theorem delay_pos (hx : 4 < x) : 0 < delay x :=
  neg_pos.mpr (log_neg (ratio_pos hx) (ratio_lt _))

theorem exp_neg_delay (hx : 4 < x) : exp (-delay x) = ratio x := by
  rw [delay,neg_neg,exp_log (ratio_pos hx)]

theorem transfer_exp (hx : 4 < x) (u : ℝ) :
    transfer x u = (2+√x)^2/4 * exp u * (1-ratio x*exp (-u))^2 := by
  have hq := ratio_pos hx
  have hd : exp (delay x) = (ratio x)⁻¹ := by rw [delay,exp_neg,exp_log hq]
  rw [transfer,cosh_eq,exp_add,neg_add,exp_add,exp_neg_delay hx,hd,exp_neg,
    ← ratio_mul hx.le]
  field_simp
  ring

theorem transfer_zero (hx : 4 < x) : transfer x 0 = 4 := by
  rw [transfer_exp hx,neg_zero,exp_zero,mul_one,mul_one,ratio_one]
  field_simp

theorem exp_shift (hx : 4 < x) (hu : 0 ≤ u) :
    4 * exp (u+shift x u) = transfer x u := by
  have h := (mul_le_of_le_one_right (ratio_pos hx).le (clip_mem u).2).trans_lt (ratio_lt x)
  rw [transfer_exp hx,shift,exp_add,two_mul,exp_add,exp_sub,
    exp_log (sub_pos.mpr h),exp_log (sub_pos.mpr (ratio_lt x)),clip_eq hu,ratio_one]
  field_simp

theorem shift_nonneg (hx : 4 ≤ x) (u : ℝ) : 0 ≤ shift x u := by
  have hq : 0 ≤ ratio x := by
    exact div_nonneg (sub_nonneg.mpr (le_sqrt_of_sq_le (by linarith))) (by positivity)
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (log_le_log (sub_pos.mpr (ratio_lt x))
    (sub_le_sub_left (mul_le_of_le_one_right hq (clip_mem _).2) _)))

theorem exp_offset (x z : ℝ) :
    exp (z + offset x z) = exp z * (2+√(4+(x-4)*clip z))^2 / (2+√x)^2 := by
  rw [offset,exp_add,two_mul,exp_add,exp_sub,exp_log (by positivity),exp_log (by positivity)]
  field_simp

theorem offset_aux (hx : 4 ≤ x) (hz : 0 ≤ z) :
    exp z * (√(4+(x-4)*clip z))^2 = 4 * exp z + (x-4) := by
  have ht := (clip_mem z).1
  have ha := sub_nonneg.mpr hx
  rw [sq_sqrt (by positivity),clip_eq hz,exp_neg]
  field_simp

theorem offset_nonneg (hx : 4 ≤ x) (hz : 0 ≤ z) : 0 ≤ z+offset x z := by
  let b := √(4+(x-4)*clip z)
  have h₀ : 0 ≤ b := sqrt_nonneg _
  have h₁ := one_le_exp_iff.mpr hz
  have h₂ : exp z * b^2 = 4 * exp z + (x-4) := offset_aux hx hz
  have h₃ : √x ≤ exp z * b := by
    apply sqrt_le_iff.mpr
    rw [mul_pow]
    have hle : exp z ≤ exp z ^ 2 := by nlinarith
    have hbb := mul_le_mul_of_nonneg_right hle (sq_nonneg b)
    exact ⟨by positivity, by nlinarith⟩
  rw [← one_le_exp_iff,exp_offset,le_div_iff₀ (by positivity),one_mul]
  change (2+√x)^2 ≤ exp z * (2+b)^2
  nlinarith [sq_sqrt (by linarith : 0 ≤ x)]

theorem transfer_offset (hx : 4 < x) (hz : 0 ≤ z) :
    transfer x (z + offset x z) = 4*exp z := by
  let b := √(4+(x-4)*clip z)
  have h₀ : 0 ≤ b := sqrt_nonneg _
  have h₁ : exp z * b^2 = 4 * exp z + (x-4) := offset_aux hx.le hz
  have h₂ : ratio x * exp (-(z+offset x z)) = (b-2)/(b+2) := by
    rw [exp_neg,exp_offset]
    change ratio x * (exp z * (2+b)^2 / (2+√x)^2)⁻¹ = _
    rw [add_comm b 2]
    field_simp
    nlinarith [ratio_mul hx.le]
  rw [transfer_exp hx,h₂,exp_offset]
  change (2+√x)^2 / 4 * (exp z * (2+b)^2 / (2+√x)^2) * (1-(b-2)/(b+2))^2 = _
  rw [add_comm b 2]
  field_simp
  ring

end Froissart.Kernel
