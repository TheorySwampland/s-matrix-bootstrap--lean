module

public import Froissart.Orthogonal
public import Froissart.HeineReal
public import Froissart.BoundaryWave
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Identification of the Neumann projection with the positive Heine kernel -/

@[expose] public section

noncomputable section

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open Polynomial MeasureTheory Set

namespace Froissart

variable {z : ℂ}

/-- The only exclusion on a complex Neumann parameter is the closed focal segment. -/
theorem neumann_intervalIntegrable (n : ℕ)
    (hz : ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ)) :
    IntervalIntegrable (fun t : ℝ => (legendre n t : ℂ) / (z - t)) volume (-1) 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (Complex.continuous_ofReal.comp (continuous_legendre n)).continuousOn.div
    (continuous_const.sub Complex.continuous_ofReal).continuousOn
    (fun t ht => sub_ne_zero.mpr (hz t ht))

theorem neumannQ_one (hz : ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ)) :
    neumannQ 1 z = z * neumannQ 0 z - 1 := by
  have h : (∫ t in (-1 : ℝ)..1, (legendre 1 t : ℂ) / (z-t)) =
      (∫ t in (-1 : ℝ)..1, z * ((legendre 0 t : ℂ) / (z - t)) - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [legendre_one, legendre_zero, Complex.ofReal_one]
    field_simp [sub_ne_zero.mpr (hz t ht)]
    ring
  rw [neumannQ, neumannQ, h,
    intervalIntegral.integral_sub ((neumann_intervalIntegrable 0 hz).const_mul z)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    Complex.real_smul]
  push_cast
  ring

theorem neumannQ_recurrence (n : ℕ) (hz : ∀ x ∈ Icc (-1 : ℝ) 1, z ≠ (x : ℂ)) :
    ((n : ℂ) + 2) * neumannQ (n + 2) z =
      (2*n + 3) * z * neumannQ (n+1) z - (n+1) * neumannQ n z := by
  let f (k : ℕ) (t : ℝ) := (legendre k t : ℂ) / (z - t)
  let P (t : ℝ) := (legendre (n+1) t : ℂ)
  have hp : IntervalIntegrable P volume (-1) 1 :=
    (Complex.continuous_ofReal.comp (continuous_legendre _)).intervalIntegrable _ _
  have h0 : (∫ t in (-1 : ℝ)..1, P t) = 0 := by
    have h := integral_mul_legendre_zero_complex 1 (n := n+1)
      (by rw [degree_one]; exact WithBot.coe_lt_coe.mpr (Nat.succ_pos n))
    simpa only [Polynomial.eval_one, one_mul] using h
  have hi (k : ℕ) : IntervalIntegrable (f k) volume (-1) 1 :=
    neumann_intervalIntegrable k hz
  have h : (∫ t in (-1 : ℝ)..1, (n + 2 : ℂ) * f (n+2) t) =
      ∫ t in (-1 : ℝ)..1, ((2*n+3 : ℂ) * z * f (n+1) t - (n+1 : ℂ) * f n t) -
        (2*n+3 : ℂ) * P t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have he := congrArg Complex.ofReal (legendre_recurrence n t)
    push_cast at he
    simp only [f, P]
    field_simp [sub_ne_zero.mpr (hz t ht)]
    linear_combination he
  rw [intervalIntegral.integral_sub (((hi (n+1)).const_mul _).sub
        ((hi n).const_mul _)) (hp.const_mul _),
      intervalIntegral.integral_sub ((hi (n+1)).const_mul _) ((hi n).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0] at h
  unfold neumannQ
  dsimp only [f] at h
  linear_combination (1/2 : ℂ) * h

theorem offSegment_of_gt {x : ℝ} (hx : 1 < x) :
    ∀ t ∈ Icc (-1 : ℝ) 1, (x:ℂ) ≠ (t:ℂ) :=
  fun t ht he => (ht.2.trans_lt hx).ne' (Complex.ofReal_injective he)

theorem neumannQ_ofReal (n : ℕ) {x : ℝ} (hx : 1 < x) :
    neumannQ n x = (qLeg n x : ℂ) := by
  have h0 : neumannQ 0 x = (qLeg 0 x : ℂ) := by
    have h : (∫ t in (-1 : ℝ)..1, (legendre 0 t : ℂ) / (x - t)) =
        (↑(Real.log ((x + 1) / (x - 1))) : ℂ) := by
      have he := intervalIntegral.integral_comp_sub_left (a := (-1 : ℝ)) (b := 1)
        (fun t : ℝ => t⁻¹) x
      rw [sub_neg_eq_add, integral_inv_of_pos (by linarith) (by linarith)] at he
      rw [← he, ← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun t _ => by
        rw [legendre_zero, Complex.ofReal_one, one_div, Complex.ofReal_inv, Complex.ofReal_sub]
    rw [neumannQ, h, qLeg_zero hx]
    push_cast
    ring
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one =>
    rw [neumannQ_one (offSegment_of_gt hx), h0, qLeg_one hx]
    push_cast
    rfl
  | more n ih₀ ih₁ =>
    have h := congrArg Complex.ofReal (qLeg_recurrence n hx)
    push_cast at h
    apply mul_left_cancel₀ (show (n + 2 : ℂ) ≠ 0 by
      exact_mod_cast (by omega : n + 2 ≠ 0))
    rw [neumannQ_recurrence n (offSegment_of_gt hx), ih₀, ih₁, h]

/-- Standard real Neumann integral in precisely the polynomial convention used by Atlas. -/
theorem qLeg_eq_integral (n : ℕ) {x : ℝ} (hx : 1 < x) :
    qLeg n x = 1 / 2 * ∫ t in (-1 : ℝ)..1, legendre n t / (x - t) := by
  apply Complex.ofReal_injective
  rw [← neumannQ_ofReal n hx, neumannQ, Complex.ofReal_mul,
    ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sub]

end Froissart
