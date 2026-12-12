module

public import ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.Definition
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint moments of positive Legendre sums

The normalization is exactly the `aeval` in the Atlas statement. The first derivative
at one controls a quadratic degree moment. We apply Markov's bound to this *finite*
sum, with real cutoff and without making a choice of rounded integer.
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- A finite nonnegative mixture in the Atlas normalization. -/
def PosExpansion (f : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℕ, ∃ w : ℕ → ℝ, (∀ k ∈ S, 0 ≤ w k) ∧
    ∀ z : ℝ, f z = ∑ k ∈ S, w k * legendre k z

theorem legendre_at_one (k : ℕ) : legendre k 1 = 1 := by
  rw [legendre, sub_self, zero_div, ← Polynomial.coeff_zero_eq_aeval_zero',
    coeff_shiftedLegendre]
  simp

/-- Extract the linear term of the shifted polynomial after the affine change. -/
theorem hasDerivAt_legendre_one (k : ℕ) :
    HasDerivAt (legendre k) ((k : ℝ) * (k + 1) / 2) 1 := by
  have hd := HasDerivAt.comp (1 : ℝ) ((shiftedLegendre k).hasDerivAt_aeval _)
    (((hasDerivAt_id' (1 : ℝ)).const_sub 1).div_const 2)
  apply hd.congr_deriv
  rw [sub_self, zero_div, ← coeff_zero_eq_aeval_zero', coeff_derivative, Nat.zero_add,
    coeff_shiftedLegendre, Nat.choose_one_right, Nat.choose_succ_self_right]
  simp
  ring

theorem endpoint_sum {f : ℝ → ℝ} {S : Finset ℕ} {w : ℕ → ℝ}
    (hf : ∀ z : ℝ, f z = ∑ k ∈ S, w k * legendre k z) :
    f 1 = ∑ k ∈ S, w k := by
  simpa only [legendre_at_one, mul_one] using hf 1

theorem endpoint_moment {f : ℝ → ℝ} {S : Finset ℕ} {w : ℕ → ℝ} {v : ℝ}
    (hf : ∀ z : ℝ, f z = ∑ k ∈ S, w k * legendre k z) (hv : HasDerivAt f v 1) :
    v = ∑ k ∈ S, w k * ((k : ℝ) * (k + 1) / 2) := by
  apply hv.unique
  rw [funext hf]
  exact HasDerivAt.fun_sum (fun k _ => (hasDerivAt_legendre_one k).const_mul (w k))

/-- If the endpoint slope is at most one quarter of the squared cutoff times
the mass, every nonnegative weight bounded below by `F` up to that cutoff
has weighted sum at least `F` times half of the mass. -/
theorem markov_lower {f : ℝ → ℝ} {S : Finset ℕ} {w g : ℕ → ℝ} {H F v : ℝ}
    (hw : ∀ k ∈ S, 0 ≤ w k) (hf : ∀ z : ℝ, f z = ∑ k ∈ S, w k * legendre k z)
    (hv : HasDerivAt f v 1) (hH : 0 < H) (hF : 0 ≤ F) (hm : 4 * v ≤ H ^ 2 * f 1)
    (hg : ∀ k : ℕ, 0 ≤ g k) (hlo : ∀ k : ℕ, (k : ℝ) ≤ H → F ≤ g k) :
    F * f 1 / 2 ≤ ∑ k ∈ S, w k * g k := by
  have hi (k : ℕ) :
      F * H ^ 2 ≤ H ^ 2 * g k + (2 * F) * ((k : ℝ) * (k + 1) / 2) := by
    rcases le_total (k : ℝ) H with hk | hk
    · exact (mul_comm F (H ^ 2)).le.trans ((mul_le_mul_of_nonneg_left (hlo k hk)
        (sq_nonneg H)).trans (le_add_of_nonneg_right (by positivity)))
    · have hq : H ^ 2 ≤ (k : ℝ) * (k + 1) := by
        nlinarith [pow_le_pow_left₀ hH.le hk 2, Nat.cast_nonneg (α := ℝ) k]
      linarith [mul_le_mul_of_nonneg_left hq hF, mul_nonneg (sq_nonneg H) (hg k)]
  have hs : F * H ^ 2 * f 1 ≤ H ^ 2 * (∑ k ∈ S, w k * g k) + 2 * F * v := by
    rw [endpoint_sum hf, endpoint_moment hf hv, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk => by
      linarith only [mul_le_mul_of_nonneg_left (hi k) (hw k hk)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hH)
  linarith only [hs, mul_le_mul_of_nonneg_left hm hF]

end Froissart.Rate
