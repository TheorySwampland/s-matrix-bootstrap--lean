module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponential square-root trajectory

The variant is normalized by subtraction at the origin. Its slope is
derived directly from the squared principal root on a neighbourhood
where it is holomorphic.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedLevy

def W (a : ℝ) (ξ : ℂ) := Complex.exp (-Complex.sqrt ((a : ℂ) - ξ))

def trajectory (g a : ℝ) (ξ : ℂ) := (g : ℂ) * (W a ξ - W a 0)

def iw (w : ℝ) : ℂ := Complex.I * w

variable {a : ℝ}

open scoped ComplexOrder in
theorem W_pow_zero (ha : 0 ≤ a) (n : ℕ) :
    W a 0 ^ n = (Real.exp (-(n:ℝ) * Real.sqrt a) : ℂ) := by
  rw [W,sub_zero,Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ha),
    Complex.ofReal_re,← Complex.exp_natCast_mul,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

open scoped ComplexOrder in
/-- The derivative of the principal root composed with a-ξ, at ξ = 0. -/
private theorem root_deriv (ha : 0 < a) :
    HasDerivAt (fun ξ : ℂ ↦ Complex.sqrt ((a:ℂ)-ξ)) (-1/(2*(Real.sqrt a:ℂ))) 0 := by
  let f := fun ξ : ℂ ↦ Complex.sqrt ((a:ℂ)-ξ)
  have hc : (a:ℂ) - 0 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ha))
  have hf : DifferentiableAt ℂ f 0 :=
    (Complex.differentiableAt_sqrt hc).comp 0
      ((hasDerivAt_id' (0:ℂ)).const_sub (a:ℂ)).differentiableAt
  have h₀ : f 0 = (Real.sqrt a : ℂ) := by
    rw [show f 0 = Complex.sqrt ((a:ℂ)-0) by rfl,sub_zero,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ha.le),Complex.ofReal_re]
  have hs : f ^ 2 = (fun ξ : ℂ ↦ (a:ℂ)-ξ) := by
    funext ξ
    change Complex.sqrt ((a:ℂ)-ξ) ^ 2 = _
    exact Complex.cpow_ofNat_inv_pow _ 2
  have h₂ := hf.hasDerivAt.pow 2
  rw [hs] at h₂
  have hd : 2 * (Real.sqrt a:ℂ) * deriv f 0 = -1 := by
    simpa [h₀] using h₂.unique ((hasDerivAt_id' (0:ℂ)).const_sub (a:ℂ))
  have hn := mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne')
  have he : deriv f 0 = -1 / (2 * (Real.sqrt a:ℂ)) :=
    (eq_div_iff hn).mpr ((mul_comm _ _).trans hd)
  rw [← he]
  exact hf.hasDerivAt

open scoped ComplexOrder in
theorem W_pow_deriv (ha : 0 < a) (n : ℕ) :
    HasDerivAt (fun ξ : ℂ ↦ W a ξ ^ n)
      ((Real.exp (-(n:ℝ) * Real.sqrt a) * ((n:ℝ)/(2*Real.sqrt a)) : ℝ) : ℂ) 0 := by
  have he : (fun ξ : ℂ ↦ W a ξ ^ n) =
      fun ξ : ℂ ↦ Complex.exp (-(n:ℂ) * Complex.sqrt ((a:ℂ)-ξ)) := by
    funext ξ
    rw [W,← Complex.exp_natCast_mul,mul_neg,neg_mul]
  rw [he]
  have hd := ((root_deriv ha).const_mul (-(n:ℂ))).cexp
  simp only [sub_zero,Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ha.le),
    Complex.ofReal_re] at hd
  convert hd using 1
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  ring

theorem trajectory_deriv (g : ℝ) (ha : 0 < a) :
    HasDerivAt (trajectory g a)
      ((g * Real.exp (-Real.sqrt a) / (2 * Real.sqrt a) : ℝ) : ℂ) 0 := by
  have hw : HasDerivAt (W a) ((Real.exp (-Real.sqrt a) * (1/(2*Real.sqrt a)) : ℝ) : ℂ) 0 := by
    simpa only [pow_one,Nat.cast_one,neg_one_mul] using W_pow_deriv ha 1
  have hd := (hw.sub_const (W a 0)).const_mul (g:ℂ)
  unfold trajectory
  convert hd using 1
  push_cast
  ring

end Froissart.SeedLevy
