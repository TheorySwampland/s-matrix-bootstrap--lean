module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform translation bound at the moving Landau edge

Use the exact primitive of the positive decreasing envelope. It is enough
to control one-sided differences of this envelope; no derivative on the
singular support boundary is used.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace Froissart.Kernel

/-- Automatic extension by zero for d ≤ 0 via the real square root. -/
def k (d : ℝ) := exp (-d) / √(1 - exp (-d))

def mass (h : ℝ) := 2 * √(1 - exp (-h))

variable {d h p : ℝ}

theorem k_nonneg (d : ℝ) : 0 ≤ k d := by unfold k; positivity

theorem k_zero (hd : d ≤ 0) : k d = 0 := by
  have he := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hd)
  rw [k,sqrt_eq_zero_of_nonpos (sub_nonpos.mpr he),div_zero]

theorem k_antitone : AntitoneOn k (Ioi 0) := by
  intro u hu v _ huv
  have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mem_Ioi.mp hu))
  exact div_le_div₀ (exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg huv))
    (Real.sqrt_pos.mpr (sub_pos.mpr h))
    (Real.sqrt_le_sqrt (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg huv)) _))

theorem mass_continuous : Continuous mass := by unfold mass; fun_prop

theorem mass_tendsto : Tendsto mass atTop (𝓝 2) := by
  have h := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hs := (tendsto_const_nhds (x := (1:ℝ))).sub h
  unfold mass
  simpa [Function.comp_def] using (hs.sqrt.const_mul 2)

theorem mass_deriv (hd : 0 < d) : HasDerivAt mass (k d) d := by
  have hp : 0 < 1 - exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h := (((((hasDerivAt_id' d).neg.exp).const_sub 1).sqrt hp.ne').const_mul 2)
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, k]
  have hq := sqrt_pos.mpr hp
  field_simp <;> ring

theorem mass_le (_hh : 0 ≤ h) : mass h ≤ 2 * √h := by
  unfold mass
  exact mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-h)])) (by norm_num)

theorem integral_positive (hh : 0 ≤ h) :
    (∫ d in Ioi (0:ℝ), k (d+h)) = 2 - mass h := by
  have hl := mass_tendsto.comp (tendsto_atTop_add_const_right _ h tendsto_id)
  have hc : Continuous (fun d : ℝ => mass (d+h)) :=
    mass_continuous.comp (continuous_id'.add continuous_const)
  simpa only [zero_add, Function.comp_apply, id] using
    integral_Ioi_of_hasDerivAt_of_nonneg (a := (0:ℝ)) (g := fun d => mass (d+h))
      (g' := fun d => k (d+h)) hc.continuousWithinAt
      (fun d hd => (mass_deriv (add_pos_of_pos_of_nonneg (mem_Ioi.mp hd) hh)).comp_of_eq d
        ((hasDerivAt_id' d).add_const h) rfl |>.congr_deriv (mul_one _))
      (fun d _ => k_nonneg _) hl

theorem integral_k : (∫ d, k d) = 2 := by
  have he : (Ioi 0).indicator k = k := by
    funext x
    by_cases hx : x ∈ Ioi (0:ℝ)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, k_zero (not_lt.mp hx)]
  rw [← he,integral_indicator measurableSet_Ioi]
  simpa [mass] using integral_positive (le_refl (0:ℝ))

theorem integrable_k : Integrable k :=
  Integrable.of_integral_ne_zero (integral_k.trans_ne (by norm_num))

theorem shift_identity (hh : 0 ≤ h) (x : ℝ) :
    |k (x+h) - k x| = (k (x+h)-k x) + 2 *
      (Ioi (0:ℝ)).indicator (fun d => k d - k (d+h)) x := by
  rcases lt_or_ge 0 x with hx|hx
  · rw [indicator_of_mem (mem_Ioi.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (k_antitone hx (by exact mem_Ioi.mpr (by linarith))
        (le_add_of_nonneg_right hh)))]
    ring
  · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from not_lt.mpr hx),
      k_zero hx, sub_zero, abs_of_nonneg (k_nonneg _)]
    ring

/-- Exact L¹ translation distance for the zero-extended singular kernel. -/
theorem shift_integral (hh : 0 ≤ h) : (∫ d, |k (d+h) - k d|) = 2 * mass h := by
  have hi := integrable_k
  have hj : Integrable (fun d => k (d+h)) := hi.comp_add_right h
  have hi₁ : Integrable (fun d => k (d+h) - k d) := hj.sub hi
  have hi₂ : Integrable (fun d => k d - k (d+h)) := hi.sub hj
  have hk := hi₂.indicator (measurableSet_Ioi (a := (0:ℝ)))
  simp_rw [shift_identity hh]
  rw [integral_add hi₁ (hk.const_mul (2:ℝ)), integral_sub hj hi,
    integral_add_right_eq_self, sub_self, zero_add, integral_const_mul,
    integral_indicator measurableSet_Ioi,integral_sub hi.integrableOn hj.integrableOn,
    integral_positive hh]
  have ht : (∫ d in Ioi (0:ℝ), k d) = 2 := by
    simpa [mass] using integral_positive (le_refl (0:ℝ))
  rw [ht]
  ring

theorem shift_bound (hh : 0 ≤ h) : (∫ d, |k (d+h) - k d|) ≤ 4 * √h := by
  rw [shift_integral hh]
  linarith only [mass_le hh]

def decay (p d : ℝ) := exp (-(p*d)) * k d

def cost (d : ℝ) := (1 + max 0 d)^2

def envelope (h d : ℝ) :=
  4 * |k (d+h) - k d| + 8 * h * k (d+h)

theorem envelope_integrable (h : ℝ) : Integrable (envelope h) :=
  (((integrable_k.comp_add_right h).sub integrable_k).abs.const_mul _).add
    ((integrable_k.comp_add_right h).const_mul _)

theorem envelope_bound (hh : h ∈ Icc (0:ℝ) 1) :
    (∫ d, envelope h d) ≤ 32 * √h := by
  have hi := integrable_k.comp_add_right h
  have hj : Integrable (fun d => |k (d+h) - k d|) := (hi.sub integrable_k).abs
  unfold envelope
  rw [integral_add (hj.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, integral_add_right_eq_self,integral_k]
  have hs : h ≤ √h := le_sqrt_of_sq_le (by nlinarith [hh.1,hh.2])
  linarith only [hs,shift_bound hh.1]

theorem cost_exp (hp : 1 ≤ p) (hd : 0 ≤ d) : cost d * exp (-(p*d)) ≤ 4 := by
  have h₁ : 1 + d ≤ 2 * exp (d/2) := by linarith [Real.add_one_le_exp (d/2)]
  rw [cost, max_eq_right hd, exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_
  rw [mul_pow,sq (exp _),← exp_add,add_halves]
  norm_num
  exact le_mul_of_one_le_left hd hp

/-- A joint envelope for all p in [1,2]. -/
theorem cost_decay (hp : 1 ≤ p) (d : ℝ) :
    cost d * decay p d ≤ 4 * k d := by
  rcases le_total 0 d with hd|hd
  · rw [decay,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost_exp hp hd) (k_nonneg d)
  · simp [decay,k_zero hd]

theorem cost_shift (hp : p ∈ Icc (1:ℝ) 2) (hh : 0 ≤ h) (d : ℝ) :
    cost d * |decay p (d+h) - decay p d| ≤ envelope h d := by
  have hp₀ : 0 ≤ p := by linarith [hp.1]
  have h₀ := k_nonneg (d+h)
  have h₁ := k_nonneg d
  have hd₀ : 0 ≤ cost d := sq_nonneg _
  rcases le_total d 0 with hd|hd
  · rw [decay,decay,k_zero hd,mul_zero,sub_zero,abs_of_nonneg (by positivity),cost,
      max_eq_left hd,add_zero,one_pow,one_mul,envelope,k_zero hd,sub_zero,abs_of_nonneg h₀]
    rcases le_total (d+h) 0 with he|he
    · simp [k_zero he]
    have he₁ : exp (-(p*(d+h))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp₀ he))
    nlinarith [mul_le_mul_of_nonneg_right he₁ h₀,mul_nonneg hh h₀]
  · have hₐ : |exp (-(p*h))-1| ≤ 2*h := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hp₀ hh))))]
      linarith [Real.add_one_le_exp (-(p*h)),mul_le_mul_of_nonneg_right hp.2 hh]
    have he : decay p (d+h) - decay p d =
        exp (-(p*d)) * ((k (d+h) - k d) + (exp (-(p*h))-1)*k (d+h)) := by
      rw [decay,decay,mul_add p,neg_add,Real.exp_add]
      ring
    rw [he,abs_mul,abs_of_pos (exp_pos _),← mul_assoc]
    refine (mul_le_mul (cost_exp hp.1 hd) (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
    rw [abs_mul,abs_of_nonneg h₀,envelope]
    linarith only [mul_le_mul_of_nonneg_right hₐ h₀]

end Froissart.Kernel
