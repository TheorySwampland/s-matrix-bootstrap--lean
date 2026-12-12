module

public import Froissart.KernelIntegral
public import Froissart.KernelCoordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Compensation of the unbounded threshold translation

We retain one full factor exp(-l) after absorbing the polynomial output
cost in exp(-(p+1/2)l). This compensates the logarithmic translation
difference without differentiating at x = 4.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Kernel

def damp (p l : ℝ) := exp (-((p+1/2)*l))

def allowance (A : ℝ) := 216 * (2+A)^2

variable {p p' l m z R A : ℝ}

theorem allowance_pos (ha : 0 ≤ A) : 0 < allowance A := by unfold allowance; positivity

theorem damp_pos (p l : ℝ) : 0 < damp p l := exp_pos _

theorem damp_cubic (hp : 1 ≤ p) (hl : 0 ≤ l) :
    (1+l)^3 * damp p l ≤ 216 * exp (-l) := by
  have h : 1+l ≤ 6 * exp (l/6) := by linarith [add_one_le_exp (l/6)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3)
    (damp_pos p l).le).trans ?_
  rw [mul_pow,damp,← exp_natCast_mul,mul_assoc,← exp_add]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hp hl]

theorem cost_translate (ha : 0 ≤ A) (hl : 0 ≤ l) (hz : z ≤ R+l+A+1) :
    cost z ≤ (2+A)^2 * (1+l)^2 * cost R := by
  have hh : 1 + max 0 z ≤ (2+A)*(1+l)*(1+max 0 R) := by
    have hl₁ : 2+l+A ≤ (2+A)*(1+l) := by nlinarith
    have hu : 1 + max 0 z ≤ 2+l+A+max 0 R := by
      rw [add_max]
      exact max_le (by linarith [le_max_left (0:ℝ) R]) (by linarith [le_max_right (0:ℝ) R])
    have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ (2+A)*(1+l) by linarith) (le_max_left (0:ℝ) R)
    exact hu.trans (by nlinarith)
  simpa only [cost,mul_pow] using pow_le_pow_left₀ (by positivity) hh 2

theorem damp_cost_mul (hp : 1 ≤ p) (ha : 0 ≤ A) (hl : 0 ≤ l) (hz : z ≤ R+l+A+1) :
    cost z * damp p l * (1+l) ≤ allowance A * exp (-l) * cost R := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_translate ha hl hz) (damp_pos p l).le)
      (by positivity : 0 ≤ 1+l)).trans ?_
  calc
    _ = (2+A)^2 * cost R * ((1+l)^3 * damp p l) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (damp_cubic hp hl)
      (mul_nonneg (sq_nonneg (2+A)) (cost_pos R).le)).trans_eq (by unfold allowance; ring)

theorem damp_cost (hp : 1 ≤ p) (ha : 0 ≤ A) (hl : 0 ≤ l) (hz : z ≤ R+l+A+1) :
    cost z * damp p l ≤ allowance A * exp (-l) * cost R :=
  (le_mul_of_one_le_right (mul_nonneg (cost_pos _).le (damp_pos _ _).le)
    (le_add_of_nonneg_right hl)).trans (damp_cost_mul hp ha hl hz)

/-- A Lipschitz estimate in q = exp(-l), on the side m ≤ l.
The right hand side has the attenuation evaluated at m. -/
theorem damp_delay (hp : p ∈ Icc (1:ℝ) 2) (_hm : 0 ≤ m) (hml : m ≤ l) :
    |damp p l - damp p m| ≤ 3 * damp p m * (1 - exp (-(l-m))) := by
  let t := exp (-(l-m))
  have ht : 0 ≤ t := (exp_pos _).le
  have ht' : t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hx : t^3 ≤ exp (-((p+1/2)*(l-m))) := by
    unfold t
    rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hml)]
  have hy : exp (-((p+1/2)*(l-m))) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith [hp.1]) (sub_nonneg.mpr hml)))
  have hz : 1-exp (-((p+1/2)*(l-m))) ≤ 3*(1-t) := by
    nlinarith [mul_nonneg (sq_nonneg (1-t)) (by linarith : 0 ≤ t+2)]
  have he : damp p l = damp p m * exp (-((p+1/2)*(l-m))) := by
    unfold damp
    rw [← exp_add]
    ring_nf
  rw [abs_sub_comm,he,← mul_one_sub,abs_mul,abs_of_pos (damp_pos _ _),
    abs_of_nonneg (sub_nonneg.mpr hy)]
  exact (mul_le_mul_of_nonneg_left hz (damp_pos p m).le).trans_eq (by unfold t; ring)

theorem damp_power_ordered (hp : 1 ≤ p) (hpp : p ≤ p')
    (ha : 0 ≤ A) (hm : 0 ≤ m) (hz : z ≤ R+m+A+1) :
    cost z * |damp p m - damp p' m| ≤ allowance A * |p-p'| * cost R := by
  have he : damp p' m = damp p m * exp (-((p'-p)*m)) := by
    unfold damp
    rw [← exp_add]
    ring_nf
  have hv := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hpp) hm))
  have h : 1 - exp (-((p'-p)*m)) ≤ (1+m)*(p'-p) := by
    linarith only [hpp,add_one_le_exp (-((p'-p)*m))]
  rw [he,← mul_one_sub,abs_mul,abs_of_pos (damp_pos _ _),
    abs_of_nonneg (sub_nonneg.mpr hv),← mul_assoc,abs_sub_comm p p',
    abs_of_nonneg (sub_nonneg.mpr hpp)]
  have h₁ := (damp_cost_mul hp ha hm hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (allowance_pos ha).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr hm))) (cost_pos _).le)
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (cost_pos _).le (damp_pos _ _).le)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hpp)).trans_eq (by ring)

theorem damp_power (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (ha : 0 ≤ A) (hm : 0 ≤ m) (hz : z ≤ R+m+A+1) :
    cost z * |damp p m - damp p' m| ≤ allowance A * |p-p'| * cost R := by
  rcases le_total p p' with h|h
  · exact damp_power_ordered hp h ha hm hz
  rw [abs_sub_comm,abs_sub_comm p p']
  exact damp_power_ordered hp' h ha hm hz

theorem damp_change (hp : p ∈ Icc (1:ℝ) 2) (hp' : 1 ≤ p')
    (ha : 0 ≤ A) (hm : 0 ≤ m) (hml : m ≤ l) (hz : z ≤ R+m+A+1) :
    cost z * |damp p l - damp p' m| ≤
      allowance A * (3*|exp (-l)-exp (-m)| + |p-p'|) * cost R := by
  have hv : 0 ≤ 1 - exp (-(l-m)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have he : exp (-m) * (1 - exp (-(l-m))) = |exp (-l) - exp (-m)| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg hml))),
      mul_sub,mul_one,← exp_add,show -m + -(l-m) = -l by ring]
    ring
  have hδ : cost z * |damp p l - damp p m| ≤
      allowance A * (3*|exp (-l) - exp (-m)|) * cost R := by
    refine (mul_le_mul_of_nonneg_left (damp_delay hp hm hml) (cost_pos _).le).trans ?_
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right (damp_cost hp.1 ha hm hz) hv]
  have h₁ := damp_power hp.1 hp' ha hm hz
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (damp p m) _) (cost_pos _).le).trans ?_
  rw [mul_add]
  exact (add_le_add hδ h₁).trans_eq (by ring)

/-- A square-root displacement at cost exp(-l) has a uniform modulus
in the compact coordinate exp(-l). -/
theorem damp_sqrt (hm : 0 ≤ m) (hml : m ≤ l) :
    exp (-l) * √|l-m| ≤ √|exp (-l) - exp (-m)| := by
  have hq := exp_le_one_iff.mpr (neg_nonpos.mpr (hm.trans hml))
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (l-m)) (exp_pos (-l)).le
  rw [← exp_add,show -l+(l-m) = -m by ring] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hml),
    abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg hml)))]
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (sub_nonneg.mpr hml)]
  have h₂ := mul_le_of_le_one_right (exp_pos (-l)).le hq
  nlinarith [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hml)]

end Froissart.Kernel
