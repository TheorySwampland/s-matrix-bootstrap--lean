/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

-- Atlas 61 extract from TauCeti e0c9948c. Retain the symmetric interval results only.
public section

namespace intervalIntegral

/-- **An almost-everywhere odd integrand integrates to zero over a symmetric interval.** No
integrability hypothesis is needed: the substitution `t ↦ -t` maps `[-R, R]` to itself, so the
integral equals its own negative. Pointwise oddness gives the hypothesis via
`Filter.Eventually.of_forall`. -/
@[simp]
theorem integral_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hodd : ∀ᵐ t, g (-t) = -g t) (R : ℝ) :
    ∫ t in (-R)..R, g t = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -R) (b := R) g
  rw [neg_neg, intervalIntegral.integral_congr_ae (hodd.mono fun t ht _ ↦ ht),
    intervalIntegral.integral_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
  -- `h` says twice the integral vanishes; in a real vector space that forces `0`.
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The integral from `0` to `-R` of an almost-everywhere even integrand is the negative of its
integral from `0` to `R`. No integrability hypothesis is needed. -/
theorem integral_zero_neg_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (heven : ∀ᵐ t, g (-t) = g t) (R : ℝ) :
    ∫ t in (0 : ℝ)..-R, g t = -∫ t in (0 : ℝ)..R, g t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := R) g
  rw [intervalIntegral.integral_congr_ae (heven.mono fun t ht _ ↦ ht), neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

open MeasureTheory Set in
/-- **An almost-everywhere even integrand integrates over `[-R, R]` to twice its integral from
`0` to `R`.** Here `R : ℝ` is arbitrary, and no integrability hypothesis is needed: since
`uIcc 0 R ⊆ uIcc (-R) R`, if `g` is not interval integrable from `0` to `R` then it is not
interval integrable from `-R` to `R`, and both sides are `0`. -/
theorem integral_eq_two_smul_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (heven : ∀ᵐ t, g (-t) = g t) (R : ℝ) :
    ∫ t in (-R)..R, g t = (2 : ℝ) • ∫ t in (0 : ℝ)..R, g t := by
  by_cases hg : IntervalIntegrable g volume 0 R
  · have h1 : IntervalIntegrable g volume (-R) 0 := by
      simpa using ((IntervalIntegrable.iff_comp_neg (f := g)).1 hg).symm.congr_ae
        (ae_restrict_of_ae heven)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 hg,
      intervalIntegral.integral_symm 0 (-R), integral_zero_neg_of_even heven, neg_neg, two_smul]
  · rw [intervalIntegral.integral_undef hg, smul_zero]
    refine intervalIntegral.integral_undef fun h ↦ hg (h.mono_set (uIcc_subset_uIcc
      (mem_uIcc.2 ?_) right_mem_uIcc))
    rcases le_total 0 R with hR | hR
    · exact Or.inl ⟨by linarith, hR⟩
    · exact Or.inr ⟨hR, by linarith⟩

end intervalIntegral
