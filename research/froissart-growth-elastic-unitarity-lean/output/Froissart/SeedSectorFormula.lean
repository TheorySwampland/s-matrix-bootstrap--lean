module

public import Froissart.SeedSectorSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Identification of the angular series with the same exponential quotient

At ordinary points take the two trajectory values U,V and their common
divisor v. The forward point has its own formula from the first derivative
of the powers. No zero denominator is used to represent that limit.
-/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace Froissart.SeedSector

open Rate

def H (y : ℝ) : ℂ := anchor + y

theorem H_eq (y : ℝ) : H y = ((8 + y : ℝ) : ℂ) - (π : ℂ) * Complex.I := by
  unfold H anchor
  push_cast
  ring

def bump (d b y : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((d : ℂ) * H y * (z - b) / 2)

def quotient (d b y : ℝ) (U V v : ℂ) : ℂ :=
  (Real.exp ((8 + y) / 2) : ℂ) * H y * ((bump d b y U - bump d b y V) / v)

def diagonal (d y : ℝ) (c : ℂ) : ℂ :=
  (Real.exp ((8 + y) / 2) : ℂ) * H y * ((d : ℂ) * H y / 2) * c

variable {P : ℕ → ℝ → ℝ} {u B X : ℝ} {U V v c : ℂ}

theorem power_series (r z : ℂ) :
    HasSum (fun n : ℕ => r ^ n / (n.factorial : ℂ) * z ^ n) (Complex.exp (r * z)) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_div_hasSum_exp (r * z)).congr_fun ?_
  intro n
  rw [mul_pow]
  ring

theorem power_cast (d : ℝ) (x : ℝ → ℝ) (n : ℕ) (u : ℝ) :
    (power d x n u : ℂ) = ((d * x u / 2 : ℝ) : ℂ) ^ n / (n.factorial : ℂ) := by
  simp only [power, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]

theorem row_quotient (d b : ℝ) (A : ℂ) (n : ℕ)
    (hP : ∀ k : ℕ, (P k u : ℂ) = (U ^ k - V ^ k) / v) :
    row P d b A n u = phase d b * A *
      ((U ^ n * Complex.exp (step d * U) - V ^ n * Complex.exp (step d * V)) / v) := by
  rw [row_factor]
  refine congrArg (fun z => phase d b * A * z) ?_
  apply HasSum.tsum_eq
  have ha := (power_series (step d) U).mul_left (U ^ n)
  have hb := (power_series (step d) V).mul_left (V ^ n)
  refine ((ha.sub hb).div_const v).congr_fun ?_
  intro m
  rw [hP (n + m), pow_add, pow_add]
  ring

/-- Sum in the outer index only after evaluating the inner exponential.
The identity needs no rearrangement of a double sum. -/
theorem term_quotient (d b : ℝ) (x : ℝ → ℝ)
    (hP : ∀ k : ℕ, (P k u : ℂ) = (U ^ k - V ^ k) / v) :
    HasSum (fun n => term P d b x n u)
      (phase d b * H (x u) *
        ((Complex.exp (step d * U) * Complex.exp (((d * x u / 2 : ℝ) : ℂ) * U) -
          Complex.exp (step d * V) * Complex.exp (((d * x u / 2 : ℝ) : ℂ) * V)) / v)) := by
  let r : ℂ := ((d * x u / 2 : ℝ) : ℂ)
  have ha := (power_series r U).mul_left (Complex.exp (step d * U))
  have hb := (power_series r V).mul_left (Complex.exp (step d * V))
  refine (((ha.sub hb).div_const v).mul_left (phase d b * H (x u))).congr_fun ?_
  intro n
  rw [term, power_cast, combination, row_quotient d b anchor n hP, row_quotient d b 1 n hP]
  unfold r H
  ring

theorem merge_exp (d b y : ℝ) (z : ℂ) :
    (prefactor d b y : ℂ) * phase d b *
      (Complex.exp (step d * z) * Complex.exp (((d * y / 2 : ℝ) : ℂ) * z)) =
      (Real.exp ((8 + y) / 2) : ℂ) * bump d b y z := by
  simp only [prefactor, phase, bump, Complex.ofReal_exp, ← Complex.exp_add]
  apply congrArg Complex.exp
  unfold step H
  push_cast
  ring

theorem direct_quotient (d b : ℝ) (x : ℝ → ℝ)
    (hP : ∀ k : ℕ, (P k u : ℂ) = (U ^ k - V ^ k) / v) :
    direct P d b x u = quotient d b (x u) U V v := by
  rw [direct, outer, (term_quotient d b x hP).tsum_eq]
  calc
    _ = H (x u) * (((Real.exp ((8 + x u) / 2) : ℂ) * bump d b (x u) U -
        (Real.exp ((8 + x u) / 2) : ℂ) * bump d b (x u) V) / v) := by
      rw [← merge_exp, ← merge_exp]
      ring
    _ = _ := by unfold quotient; ring

/-! ## The removable forward point -/

/-- The derivative of the n-th power at z, with the constant term included. -/
def delta (n : ℕ) (z : ℂ) : ℂ := (n : ℂ) * z ^ (n - 1)

theorem delta_add (n m : ℕ) (z : ℂ) :
    delta (n + m) z = delta n z * z ^ m + z ^ n * delta m z := by
  cases n with
  | zero => simp [delta]
  | succ n =>
    cases m with
    | zero => simp [delta]
    | succ m =>
      simp only [delta, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
        show n + 1 + (m + 1) - 1 = n + (m + 1) by omega, Nat.add_sub_cancel]
      rw [pow_add]
      simp only [pow_succ]
      ring

theorem delta_series (r z : ℂ) :
    HasSum (fun n : ℕ => r ^ n / (n.factorial : ℂ) * delta n z)
      (r * Complex.exp (r * z)) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  simp only [delta, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  refine ((power_series r z).mul_left r).congr_fun ?_
  intro n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, pow_succ]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn' : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem row_diagonal (d b : ℝ) (A : ℂ) (n : ℕ)
    (hP : ∀ k : ℕ, (P k u : ℂ) = c * delta k b) :
    row P d b A n u = A * c * (delta n b + step d * (b : ℂ) ^ n) := by
  have hh : HasSum (fun m : ℕ => step d ^ m / (m.factorial : ℂ) * (P (n + m) u : ℂ))
      (c * (delta n b * Complex.exp (step d * b) +
        (b : ℂ) ^ n * (step d * Complex.exp (step d * b)))) := by
    have ha := (power_series (step d) b).mul_left (delta n b)
    have hb := (delta_series (step d) b).mul_left ((b : ℂ) ^ n)
    refine ((ha.add hb).mul_left c).congr_fun ?_
    intro m
    rw [hP (n + m), delta_add]
    ring
  have he : phase d b * Complex.exp (step d * b) = 1 := by
    rw [phase, ← Complex.exp_add, show -(b : ℂ) * step d + step d * b = 0 by ring,
      Complex.exp_zero]
  rw [row_factor, hh.tsum_eq]
  calc
    _ = phase d b * Complex.exp (step d * b) *
        (A * c * (delta n b + step d * (b : ℂ) ^ n)) := by ring
    _ = _ := by rw [he, one_mul]

theorem term_diagonal (d b : ℝ) (x : ℝ → ℝ)
    (hP : ∀ k : ℕ, (P k u : ℂ) = c * delta k b) :
    HasSum (fun n => term P d b x n u)
      (H (x u) * c * (((d * x u / 2 : ℝ) : ℂ) * Complex.exp (((d * x u / 2 : ℝ) : ℂ) * b) +
        step d * Complex.exp (((d * x u / 2 : ℝ) : ℂ) * b))) := by
  let r : ℂ := ((d * x u / 2 : ℝ) : ℂ)
  have ha := delta_series r b
  have hb := (power_series r b).mul_left (step d)
  refine ((ha.add hb).mul_left (H (x u) * c)).congr_fun ?_
  intro n
  rw [term, power_cast, combination, row_diagonal d b anchor n hP, row_diagonal d b 1 n hP]
  unfold r H
  ring

theorem direct_diagonal (d b : ℝ) (x : ℝ → ℝ)
    (hP : ∀ k : ℕ, (P k u : ℂ) = c * delta k b) :
    direct P d b x u = diagonal d (x u) c := by
  have he : (prefactor d b (x u) : ℂ) * Complex.exp (((d * x u / 2 : ℝ) : ℂ) * b) =
      (Real.exp ((8 + x u) / 2) : ℂ) := by
    simp only [prefactor, Complex.ofReal_exp, ← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  rw [direct, outer, (term_diagonal d b x hP).tsum_eq, diagonal, ← he]
  have hh : (d : ℂ) * H (x u) / 2 = ((d * x u / 2 : ℝ) : ℂ) + step d := by
    unfold H step
    push_cast
    ring
  rw [hh]
  ring

/-- Applications supply the two ordinary mode values and the true
derivative datum c at the common endpoint. -/
theorem Modes.formula_sector {d b : ℝ} {x : ℝ → ℝ} (h : Modes P B) (hs : Small d b)
    (hx : PosLimit X x) (U V v : ℝ → ℂ) (c : ℂ)
    (hP : ∀ u ∈ Ico (-1 : ℝ) 1, ∀ n : ℕ, (P n u : ℂ) = (U u ^ n - V u ^ n) / v u)
    (h₁ : ∀ n : ℕ, (P n 1 : ℂ) = c * delta n b) :
    Sector (cost B X d b) (fun u =>
      if u = 1 then diagonal d (x u) c else quotient d b (x u) (U u) (V u) (v u)) := by
  refine (h.direct_sector hs hx).congr ?_
  intro u hu
  dsimp only
  by_cases he : u = 1
  · subst u
    rw [ite_eq_left rfl]
    exact direct_diagonal d b x h₁
  · rw [ite_eq_right he]
    exact direct_quotient d b x (hP u ⟨hu.1, lt_of_le_of_ne hu.2 he⟩)

end Froissart.SeedSector
