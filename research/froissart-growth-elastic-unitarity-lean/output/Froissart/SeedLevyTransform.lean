module

public import Froissart.SeedGaussian
public import Froissart.SeedLevyBase
public import Froissart.SeedLevyMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lévy transform and its shifted trajectory

This is the exponential square-root variant. Its powers are represented
without a convolution-uniqueness argument. The change of variables is made
on the positive x-axis for the entire half-plane Re ξ < a.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped ENNReal

namespace Froissart.SeedLevy

variable {a : ℝ} {n : ℕ} {ξ : ℂ}

private theorem weighted_exp (a : ℝ) (n : ℕ) (ξ : ℂ) (x : ℝ) :
    density a n x • Complex.exp (ξ * radius x) =
      (normalizer n : ℂ) * SeedGaussian.integrand n (a - ξ) x := by
  rw [Complex.real_smul,density,Complex.ofReal_mul,Complex.ofReal_exp,
    mul_assoc,← Complex.exp_add,SeedGaussian.integrand]
  congr 2
  unfold radius
  push_cast
  ring

private theorem parameter_pos (hξ : ξ.re < a) : 0 < ((a:ℂ)-ξ).re := by
  rw [Complex.sub_re,Complex.ofReal_re]
  exact sub_pos.mpr hξ

private theorem index_real (hn : 1 ≤ n) : 0 < (n:ℝ) :=
  Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)

private theorem normalization (hn : 1 ≤ n) :
    (normalizer n : ℂ) * ((Real.sqrt Real.pi : ℂ) / (2 * ((n:ℝ):ℂ))) = 1 := by
  have he : normalizer n * (Real.sqrt Real.pi / (2 * (n:ℝ))) = 1 := by
    have hn' := index_real hn
    have hp : 0 < Real.sqrt Real.pi := by positivity
    unfold normalizer
    field_simp
    <;> ring
  simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one]
    using congrArg Complex.ofReal he

theorem laplace_integrable (hn : 1 ≤ n) (hξ : ξ.re < a) :
    Integrable (fun r : ℝ ↦ Complex.exp (ξ * r)) (μ a n) := by
  apply (integrable_iff a n (f := fun r : ℝ ↦ Complex.exp (ξ*r)) (by fun_prop)).mpr
  simp_rw [weighted_exp]
  exact (SeedGaussian.integrable (index_real hn) (parameter_pos hξ)).const_mul _

theorem laplace (hn : 1 ≤ n) (hξ : ξ.re < a) :
    (∫ r : ℝ, Complex.exp (ξ * r) ∂μ a n) = W a ξ ^ n := by
  rw [integral_eq a n (f := fun r : ℝ ↦ Complex.exp (ξ*r)) (by fun_prop)]
  simp_rw [weighted_exp]
  rw [integral_const_mul, SeedGaussian.integral (index_real hn) (parameter_pos hξ),
    ← mul_assoc, normalization hn, one_mul, W, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem total_real (ha : 0 < a) (hn : 1 ≤ n) :
    (μ a n).real univ = Real.exp (-(n:ℝ) * Real.sqrt a) := by
  have h := laplace hn (a := a) (ξ := 0) (by simpa using ha)
  rw [W_pow_zero ha.le] at h
  apply Complex.ofReal_injective
  simpa only [zero_mul,Complex.exp_zero,integral_const,Complex.real_smul,mul_one] using h

theorem total (ha : 0 < a) (hn : 1 ≤ n) :
    μ a n univ = ENNReal.ofReal (Real.exp (-(n:ℝ) * Real.sqrt a)) := by
  haveI : IsFiniteMeasure (μ a n) := finite ha.le hn
  rw [← total_real ha hn, ofReal_measureReal]

theorem total_le_one (ha : 0 < a) (hn : 1 ≤ n) : μ a n univ ≤ 1 := by
  rw [total ha hn,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))

theorem representation (ha : 0 < a) (hξ : ξ.re < a) {g : ℝ} (hg : 0 ≤ g) :
    trajectory g a ξ =
      ∫ r : ℝ, Complex.exp (ξ*r) - 1 ∂(ENNReal.ofReal g • μ a 1) := by
  haveI : IsFiniteMeasure (μ a 1) := finite ha.le le_rfl
  have h₀ : (∫ _ : ℝ, (1:ℂ) ∂μ a 1) = W a 0 := by
    simpa only [zero_mul,Complex.exp_zero,pow_one] using
      laplace (n := 1) le_rfl (a := a) (ξ := 0) (by simpa using ha)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hg, Complex.real_smul,
    integral_sub (laplace_integrable le_rfl hξ) (integrable_const _), h₀,
    laplace le_rfl hξ, pow_one,trajectory]

/-- Taylor powers of gW are positive scalar multiples of the explicit measures. -/
theorem scaled_power {g : ℝ} (hg : 0 ≤ g) (hn : 1 ≤ n) (hξ : ξ.re < a) :
    (∫ r : ℝ, Complex.exp (ξ*r) ∂(ENNReal.ofReal (g^n) • μ a n)) =
      ((g:ℂ) * W a ξ)^n := by
  rw [integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hg _),Complex.real_smul,
    laplace hn hξ,Complex.ofReal_pow,mul_pow]

end Froissart.SeedLevy
