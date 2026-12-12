module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three real intervals for a forward peak

Split at L⁻² and 1. Only the flat majorant is used at zero. Both other
majorants are integrated on closed intervals strictly to its right.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedL1

open Set MeasureTheory
open scoped Real

variable {A L U : ℝ} {g : ℝ → ℝ}

/-- On [1/L²,1] use the primitive −(2A/L)/√y. -/
private theorem middle_integral (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hi : IntervalIntegrable g volume (L ^ 2)⁻¹ 1)
    (hb : ∀ y ∈ Ioc (0 : ℝ) 1, g y ≤ A / (L * (√y) ^ 3)) :
    (∫ y in (L ^ 2)⁻¹..1, g y) ≤ 2 * A := by
  let a := (L ^ 2)⁻¹
  let G (y : ℝ) := A / (L * (√y) ^ 3)
  let F (y : ℝ) := -(2 * A / L) / √y
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hd (y : ℝ) (hy : y ∈ uIcc a 1) : HasDerivAt F (G y) y := by
    rw [uIcc_of_le ha₁] at hy
    have hy₀ := ha.trans_le hy.1
    have hq := Real.sqrt_pos.mpr hy₀
    refine ((hasDerivAt_const y (-(2 * A / L))).fun_div
      (Real.hasDerivAt_sqrt hy₀.ne') hq.ne').congr_deriv ?_
    dsimp only [G]
    field_simp <;> ring
  have hc : ContinuousOn G (Icc a 1) :=
    continuousOn_const.div (continuousOn_const.mul (Real.continuous_sqrt.pow 3).continuousOn)
      (fun _ hy => mul_ne_zero hL₀.ne' (pow_ne_zero _ (Real.sqrt_pos.mpr (ha.trans_le hy.1)).ne'))
  have hj : IntervalIntegrable G volume a 1 := hc.intervalIntegrable_of_Icc ha₁
  refine (intervalIntegral.integral_mono_on ha₁ hi hj
    (fun y hy => hb y ⟨ha.trans_le hy.1, hy.2⟩)).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hj]
  have h₁ : F 1 ≤ 0 := by
    dsimp only [F]
    rw [Real.sqrt_one, div_one]
    exact neg_nonpos.mpr (by positivity)
  have h₂ : F a = -(2 * A) := by
    dsimp only [F, a]
    rw [Real.sqrt_inv, Real.sqrt_sq hL₀.le, div_inv_eq_mul, neg_mul, div_mul_cancel₀ _ hL₀.ne']
  linarith only [h₁, h₂]

/-- On [1,U] use the primitive −A/y. -/
private theorem tail_integral (hA : 0 ≤ A) (hU : 1 ≤ U)
    (hi : IntervalIntegrable g volume 1 U)
    (hb : ∀ y ∈ Icc (1 : ℝ) U, g y ≤ A / y ^ 2) :
    (∫ y in (1 : ℝ)..U, g y) ≤ A := by
  let F (y : ℝ) := -A / y
  let G (y : ℝ) := A / y ^ 2
  have hd (y : ℝ) (hy : y ∈ uIcc 1 U) : HasDerivAt F (G y) y := by
    rw [uIcc_of_le hU] at hy
    have hy₀ := zero_lt_one.trans_le hy.1
    refine ((hasDerivAt_const y (-A)).fun_div (hasDerivAt_id' y) hy₀.ne').congr_deriv ?_
    simp [G]
  have hc : ContinuousOn G (Icc 1 U) :=
    continuousOn_const.div (continuous_id'.pow 2).continuousOn
      (fun _ hy => pow_ne_zero _ (zero_lt_one.trans_le hy.1).ne')
  have hj : IntervalIntegrable G volume 1 U := hc.intervalIntegrable_of_Icc hU
  refine (intervalIntegral.integral_mono_on hU hi hj hb).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hj]
  have h₁ : F U ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hA) (zero_le_one.trans hU)
  have h₂ : F 1 = -A := div_one _
  linarith only [h₁, h₂]

/-- The logarithmic parameter may be any L ≥ 1. Neither a sign condition
on g nor a relation between L and the endpoint U is required. -/
theorem integral_three (hU : 1 ≤ U) (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hc : ContinuousOn g (Icc 0 U))
    (hsmall : ∀ y ∈ Icc (0 : ℝ) 1, g y ≤ A * L ^ 2)
    (hmiddle : ∀ y ∈ Ioc (0 : ℝ) 1, g y ≤ A / (L * (√y) ^ 3))
    (hlarge : ∀ y ∈ Icc (1 : ℝ) U, g y ≤ A / y ^ 2) :
    (∫ y in (0 : ℝ)..U, g y) ≤ 4 * A := by
  let a := (L ^ 2)⁻¹
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hs : IntervalIntegrable g volume 0 a :=
    (hc.mono (Icc_subset_Icc le_rfl (ha₁.trans hU))).intervalIntegrable_of_Icc ha.le
  have hm : IntervalIntegrable g volume a 1 :=
    (hc.mono (Icc_subset_Icc ha.le hU)).intervalIntegrable_of_Icc ha₁
  have hl : IntervalIntegrable g volume 1 U :=
    (hc.mono (Icc_subset_Icc zero_le_one le_rfl)).intervalIntegrable_of_Icc hU
  have h₀ : (∫ y in (0 : ℝ)..a, g y) ≤ A := by
    have hb := intervalIntegral.integral_mono_on ha.le hs
      (show IntervalIntegrable (fun _ : ℝ => A * L ^ 2) volume 0 a from intervalIntegrable_const)
      (fun y hy => hsmall y ⟨hy.1, hy.2.trans ha₁⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
    exact hb.trans_eq (by unfold a; field_simp)
  have h₁ := middle_integral hA hL hm hmiddle
  have h₂ := tail_integral hA hU hl hlarge
  rw [← intervalIntegral.integral_add_adjacent_intervals (hs.trans hm) hl,
    ← intervalIntegral.integral_add_adjacent_intervals hs hm]
  exact (add_le_add (add_le_add h₀ h₁) h₂).trans_eq (by ring)

end Froissart.SeedL1
