module

public import Froissart.Neumann
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
public import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues
public import TauCeti.Analysis.SpecialFunctions.Legendre.SchlafliLaplace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Legendre normalization and orthogonality on the real interval

We use the TauCeti Schläfli–Laplace integral and polynomial recurrence.
Integration by parts applied to Rodrigues' formula gives the complex polynomial
test directly. It also suffices for the real and complex resolvent formulas.
-/

@[expose] public section

open Polynomial MeasureTheory Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

theorem legendre_eval (n : ℕ) (x : ℝ) :
    legendre n x = ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x)/2) := by
  rw [Polynomial.eval_map]
  rfl

theorem legendre_coe (n : ℕ) (x : ℝ) :
    (legendre n x : ℂ) =
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x:ℂ))/2) := by
  have h := ringHom_eval₂_intCastRingHom (shiftedLegendre n) Complex.ofRealHom ((1-x)/2)
  rw [legendre_eval, eval_map, eval_map]
  simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat] using h

theorem abs_legendre_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |legendre n x| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, legendre_coe]
  exact Complex.norm_legP_le_one n hx.1 hx.2

theorem legendre_recurrence (n : ℕ) (x : ℝ) :
    (n + 2 : ℝ) * legendre (n+2) x =
      (2*n + 3) * x * legendre (n+1) x - (n+1) * legendre n x := by
  have h := TauCeti.shiftedLegendre_eval₂_succ_succ n ((1-x)/2)
  rw [show 1 - 2 * ((1-x)/2) = x by ring] at h
  exact h

@[simp] theorem legendre_zero (x : ℝ) : legendre 0 x = 1 := by
  simp [legendre]

@[simp] theorem legendre_one (x : ℝ) : legendre 1 x = x := by
  simp only [legendre_eval, shiftedLegendre_one, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, eval_sub, eval_one, eval_mul,
    eval_ofNat, eval_X]
  ring

private theorem ibp_zero (p q : ℂ[X]) (m : ℕ)
    (hp : ∀ k < m, (derivative^[k] p).eval 1 = 0 ∧ (derivative^[k] p).eval (-1) = 0)
    (hq : derivative^[m] q = 0) :
    (∫ x in (-1 : ℝ)..1, q.eval (x:ℂ) * (derivative^[m] p).eval (x:ℂ)) = 0 := by
  induction m generalizing q with
  | zero =>
    simp only [Function.iterate_zero_apply] at hq
    simp [hq]
  | succ m ih =>
    have hi := ih (derivative q) (fun k hk => hp k (Nat.lt_succ_of_lt hk))
      (by rwa [← Function.iterate_succ_apply])
    let r := derivative^[m] p
    have hr : r.eval 1 = 0 ∧ r.eval (-1) = 0 := hp m (Nat.lt_succ_self m)
    have hc (f : ℂ[X]) : Continuous (fun t : ℝ => f.eval (t:ℂ)) :=
      continuous_iff_continuousAt.mpr fun t => (f.hasDerivAt (t:ℂ)).comp_ofReal.continuousAt
    rw [Function.iterate_succ_apply']
    change (∫ t in (-1 : ℝ)..1, q.eval (t:ℂ) * (derivative r).eval (t:ℂ)) = 0
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => q.eval (t:ℂ)) (v := fun t : ℝ => r.eval (t:ℂ))
      (u' := fun t : ℝ => (derivative q).eval (t:ℂ))
      (v' := fun t : ℝ => (derivative r).eval (t:ℂ))
      (fun t _ => (q.hasDerivAt (t:ℂ)).comp_ofReal)
      (fun t _ => (r.hasDerivAt (t:ℂ)).comp_ofReal)
      ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
    change (∫ t in (-1 : ℝ)..1, (derivative q).eval (t:ℂ) * r.eval (t:ℂ)) = 0 at hi
    simp only [Complex.ofReal_neg, Complex.ofReal_one, hr.1, hr.2, hi, mul_zero, sub_zero]

/-- Complex test polynomials are allowed in the integral on the real line. -/
theorem integral_mul_legendre_zero_complex (q : ℂ[X]) {n : ℕ} (hq : q.degree < n) :
    (∫ x in (-1 : ℝ)..1, q.eval (x:ℂ) * (legendre n x : ℂ)) = 0 := by
  have hp : ∀ k < n, (derivative^[k] ((X^2-1 : ℂ[X])^n)).eval 1 = 0 ∧
      (derivative^[k] ((X^2-1 : ℂ[X])^n)).eval (-1) = 0 := by
    intro k hk
    obtain ⟨r, hr⟩ := pow_sub_dvd_iterate_derivative_pow (X^2-1 : ℂ[X]) n k
    rw [hr]
    simp [zero_pow (Nat.sub_pos_of_lt hk).ne']
  have h := ibp_zero _ q n hp (iterate_derivative_eq_zero_of_degree_lt hq)
  have he (x : ℝ) : (derivative^[n] ((X^2-1 : ℂ[X])^n)).eval (x:ℂ) =
      (2^n * n.factorial : ℂ) * (legendre n x : ℂ) := by
    rw [iterate_derivative_X_sq_sub_one_pow, legendre_coe]
    simp [div_eq_inv_mul]
  simp_rw [he, mul_left_comm (q.eval _) (2^n * n.factorial : ℂ)] at h
  rw [intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr n.factorial_ne_zero))

/-- Real polynomials of degree below the spin have zero partial wave. -/
theorem integral_mul_legendre_zero (q : ℝ[X]) {n : ℕ} (hq : q.degree < n) :
    (∫ x in (-1 : ℝ)..1, q.eval x * legendre n x) = 0 := by
  have h := integral_mul_legendre_zero_complex (q.map Complex.ofRealHom)
    (degree_map_le.trans_lt hq)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← intervalIntegral.integral_ofReal, ← h]
  exact intervalIntegral.integral_congr fun t _ => by
    rw [Complex.ofReal_mul]
    exact congrArg (· * (legendre n t : ℂ)) (eval_map_apply (p := q) Complex.ofRealHom t).symm

end Froissart
