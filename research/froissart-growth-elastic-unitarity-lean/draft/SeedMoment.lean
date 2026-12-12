module

public import Froissart.RatePair
public import Froissart.Orthogonal
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted power moments of the Atlas Legendre polynomials

The change of variable `u = (1 - z) / 2` absorbs the factor `1 / 2` in
`Rate.pair`. Bonnet's identity then gives coupled recurrences in the spin
and the exponent, valid even on the vanishing side of the diagonal.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open Froissart.Rate
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedMoment

/-- Shifted moment in the same normalization as the physical angular pairing. -/
def moment (n k : ℕ) : ℝ := pair (fun z : ℝ => ((1 - z) / 2) ^ k) (legendre n)

/-- A power below the spin has zero projection. -/
theorem moment_zero {n k : ℕ} (h : k < n) : moment n k = 0 := by
  let q : ℝ[X] := ((1 - X) * C ((2 : ℝ)⁻¹)) ^ k
  have hd : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le (1 : ℝ[X]) X).trans (by simp)
  have hq : q.natDegree ≤ k := by
    dsimp only [q]
    rw [natDegree_pow]
    have hc := (natDegree_mul_C_le (1 - X : ℝ[X]) ((2 : ℝ)⁻¹)).trans hd
    exact (Nat.mul_le_mul_left k hc).trans (Nat.mul_one k).le
  have he := integral_mul_legendre_zero q (n := n)
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hq.trans_lt h)))
  unfold moment pair
  refine mul_eq_zero.mpr (Or.inr ?_)
  simpa only [q, eval_pow, eval_mul, eval_sub, eval_one, eval_X, eval_C, div_eq_mul_inv] using he

/-- The constant partial wave fixes the normalization for every exponent. -/
theorem moment_spin_zero (k : ℕ) : moment 0 k = 1 / ((k : ℝ) + 1) := by
  simp only [moment, pair, legendre_zero, mul_one]
  rw [one_div (2 : ℝ), intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => (x / 2) ^ k) 1,
      intervalIntegral.inv_mul_integral_comp_div (f := fun x : ℝ => x ^ k) 2,
      show (1 - 1 : ℝ) / 2 = 0 by ring, show (1 - (-1) : ℝ) / 2 = 1 by ring,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

/-- Integrate a linear relation with one factor of the angular variable.
This also handles the initial relation between spins zero and one. -/
private theorem project (j i l k : ℕ) (a b c : ℝ)
    (h : ∀ t : ℝ, a * legendre j t = b * t * legendre i t - c * legendre l t) :
    a * moment j k = b * (moment i k - 2 * moment i (k + 1)) - c * moment l k := by
  let F (r s : ℕ) (t : ℝ) := ((1 - t) / 2) ^ s * legendre r t
  have hw : Continuous (fun t : ℝ => (1 - t) / 2) :=
    (continuous_const.sub continuous_id').div_const _
  have hi (r s : ℕ) : IntervalIntegrable (F r s) volume (-1) 1 :=
    ((hw.pow s).mul (continuous_legendre r)).intervalIntegrable _ _
  have he : (∫ t in (-1 : ℝ)..1, a * F j k t) =
      ∫ t in (-1 : ℝ)..1, b * (F i k t - 2 * F i (k + 1) t) - c * F l k t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [F]
    rw [pow_succ _ k]
    linear_combination ((1 - t) / 2) ^ k * h t
  rw [intervalIntegral.integral_sub (((hi i k).sub
      ((hi i (k + 1)).const_mul 2)).const_mul b) ((hi l k).const_mul c)] at he
  simp only [intervalIntegral.integral_const_mul] at he
  rw [intervalIntegral.integral_sub (hi i k) ((hi i (k + 1)).const_mul 2),
    intervalIntegral.integral_const_mul] at he
  unfold moment pair
  dsimp only [F] at he
  linear_combination (1 / 2 : ℝ) * he

/-- One algebraic induction step. Only the strictly positive factors
`n + 2` and `n + k + 2` are cancelled. -/
private theorem advance {n k x y u v z : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (ha : (n + k + 2) * y = (n - k) * x)
    (ha' : (n + (k + 1) + 2) * v = (n - (k + 1)) * u)
    (hb : (k + 1 - n) * (n + k + 2) * u = (k + 1) ^ 2 * x)
    (hr : (n + 2) * z = (2 * n + 3) * (y - 2 * v) - (n + 1) * x) :
    (n + 1 + k + 2) * z = (n + 1 - k) * y ∧
      (k + 1 - (n + 1)) * (n + 1 + k + 2) * v = (k + 1) ^ 2 * y := by
  constructor
  · apply mul_left_cancel₀ (show (n + 2) * (n + k + 2) ≠ 0 by positivity)
    linear_combination
      (n + k + 2) * (n + k + 3) * hr -
      2 * (2 * n + 3) * (n + k + 2) * ha' + 2 * (2 * n + 3) * hb +
      ((2 * n + 3) * (n + k + 3) - (n + 2) * (n + 1 - k)) * ha
  · apply mul_left_cancel₀ (show n + k + 2 ≠ 0 by positivity)
    linear_combination
      (k - n) * (n + k + 2) * ha' - (k + 1) ^ 2 * ha - (k - n) * hb

/-- Both first-order recurrences hold without any restriction on the indices. -/
theorem moment_recurrences (n k : ℕ) :
    ((n : ℝ) + k + 2) * moment (n + 1) k = ((n : ℝ) - k) * moment n k ∧
      ((k : ℝ) + 1 - n) * ((n : ℝ) + k + 2) * moment n (k + 1) =
        ((k : ℝ) + 1) ^ 2 * moment n k := by
  induction n generalizing k with
  | zero =>
    have h1 := project 1 0 0 k 1 1 0 (by intro t; simp)
    simp only [one_mul, zero_mul, sub_zero] at h1
    simp only [Nat.zero_add, Nat.cast_zero, h1, moment_spin_zero, Nat.cast_add, Nat.cast_one]
    constructor <;> field_simp <;> ring
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih k
    have ha' := (ih (k + 1)).1
    have hr := project (n + 2) (n + 1) n k (n + 2) (2 * n + 3) (n + 1)
      (legendre_recurrence n)
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] at ha' ⊢
    exact advance (Nat.cast_nonneg n) (Nat.cast_nonneg k) ha ha' hb hr

/-- Closed form on and above the diagonal, including the phase from the
choice `(1 - z) / 2` of shifted coordinate. -/
theorem moment_add (n m : ℕ) :
    moment n (n + m) = (-1 : ℝ) ^ n * ((n + m).factorial : ℝ) ^ 2 /
      ((m.factorial : ℝ) * (2 * n + m + 1).factorial) := by
  induction n generalizing m with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, moment_spin_zero, pow_zero]
    rw [Nat.factorial_succ m]
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    push_cast
    field_simp [hm] <;> ring
  | succ n ih =>
    have h := (moment_recurrences n (n + (m + 1))).1
    rw [ih (m + 1), Nat.factorial_succ m] at h
    rw [show n.succ + m = n + (m + 1) by omega,
      show 2 * n.succ + m + 1 = (2 * n + (m + 1) + 1) + 1 by omega,
      Nat.factorial_succ (2 * n + (m + 1) + 1), Nat.succ_eq_add_one n, pow_succ (-1 : ℝ) n]
    apply mul_left_cancel₀
      (show (n : ℝ) + ((n + (m + 1) : ℕ) : ℝ) + 2 ≠ 0 by positivity)
    rw [h]
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hf : ((2 * n + (m + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hm, hf] <;> ring

end Froissart.SeedMoment
