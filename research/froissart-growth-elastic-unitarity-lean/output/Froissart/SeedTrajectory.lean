module

public import Froissart.SeedSheet
public import Froissart.SeedEntireBound
public import Froissart.SeedEllipseSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded trajectory from the exponential of a square root

U and V are the center and half divided difference. The dependence on
the chosen lip is entirely through S. The uniform estimates use both
sheets, including the threshold and coincident-root endpoint.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedTrajectory

open SeedSheet SeedEntire Set MeasureTheory
open scoped Real

def g : ℝ := 1 / 1000000
def base : ℝ := Real.exp (-√a)
def deriv : ℝ := g * base / (2 * √a)

def U (s z : ℂ) : ℂ := (g:ℂ) * (center s z - base)
def V (s z : ℂ) : ℂ := (g:ℂ) * slope s z
def value (b : Bool) (z q : ℂ) := U (S b z) z + q * V (S b z) z

theorem g_pos : 0 < g := by norm_num [g]
theorem base_pos : 0 < base := Real.exp_pos _
theorem base_le : base ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
theorem deriv_pos : 0 < deriv := by
  have := a_pos
  exact div_pos (mul_pos g_pos base_pos) (by positivity)

variable {b : Bool} {q z : ℂ} {r : ℝ}

theorem U_zero (b : Bool) : U (S b 0) 0 = 0 := by
  simp [U, S_zero, base, Complex.ofReal_exp]

theorem V_zero (b : Bool) : V (S b 0) 0 = (deriv : ℂ) := by
  rw [V, slope_zero, S_zero, deriv, base]
  push_cast
  ring

private theorem rstar (x : ℝ) : star (x:ℂ) = (x:ℂ) := Complex.conj_ofReal _

theorem U_star (s z : ℂ) : U (star s) (star z) = star (U s z) := by
  simp only [U,center_star,star_mul',star_sub,rstar]

theorem V_star (s z : ℂ) : V (star s) (star z) = star (V s z) := by
  simp only [V,slope_star,star_mul',rstar]

theorem value_neg (b : Bool) (z q : ℂ) :
    value b z (-q) = U (S b z) z - q * V (S b z) z := by
  rw [value,neg_mul,sub_eq_add_neg]

theorem value_eq (b : Bool) (hq : q^2 = z) :
    value b z q = (g:ℂ) * (Complex.exp (-R b z q) - base) := by
  rw [R,exp_neg_sub _ hq,value,U,V]
  ring

theorem value_eq_sqrt (b : Bool) (hq : q^2 = z) (hr : q.re < a) :
    value b z q = (g:ℂ) * (Complex.exp (-Complex.sqrt (a - q)) - base) := by
  rw [value_eq b hq,R_eq_sqrt b hq hr]

theorem value_norm (b : Bool) (hq : q^2 = z) : ‖value b z q‖ ≤ 2*g := by
  have hb : ‖(base:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg base_pos.le]
    exact base_le
  have he : ‖Complex.exp (-R b z q)‖ ≤ 1 := by
    rw [Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (R_re b hq))
  rw [value_eq b hq,norm_mul,Complex.norm_real,Real.norm_of_nonneg g_pos.le,mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    ((add_le_add he hb).trans_eq (by norm_num))) g_pos.le

theorem V_norm (b : Bool) (z : ℂ) : ‖V (S b z) z‖ ≤ g := by
  have hq := Complex.sq_sqrt z
  have hp := R_re b hq
  have hm := R_re b ((neg_sq (Complex.sqrt z)).trans hq)
  rw [R, neg_div, sub_neg_eq_add] at hm
  have h := (norm_center_slope_of_roots hq hp hm).2
  have hs := (S_ge b z).trans (Complex.re_le_norm _)
  rw [V,norm_mul,Complex.norm_real,Real.norm_of_nonneg g_pos.le]
  exact mul_le_of_le_one_right g_pos.le (h.trans (div_le_self zero_le_one (by linarith)))

def param (b : Bool) (z q : ℂ) (r : ℝ) := (r:ℂ) * value b z q

theorem parameter {ν : Measure ℝ} (hν : ∀ᵐ t ∂ν, t ∈ Icc (1:ℝ) 2)
    (b : Bool) (hq : q^2 = z) : SeedEllipse.Parameter ν (param b z q) :=
  SeedEllipse.Parameter.scale hν ((value_norm b hq).trans (by norm_num [g]))

/-- The beta factor is deliberately outside this primitive. -/
def primitive (s z H : ℂ) (r : ℝ) : ℂ :=
  -H * Complex.exp (H/2) * expDiv (U s z) (V s z) ((r:ℂ)*H/2) z

theorem primitive_zero (b : Bool) (H : ℂ) (r : ℝ) :
    primitive (S b 0) 0 H r = -((deriv:ℂ) * r) * Complex.exp (H/2) * H^2 := by
  rw [primitive,U_zero,V_zero,expDiv_zero,mul_zero,Complex.exp_zero]
  ring

theorem primitive_star (s z H : ℂ) (r : ℝ) :
    primitive (star s) (star z) (star H) r = star (primitive s z H r) := by
  have he : ∀ u : ℂ, star (Complex.exp u) = Complex.exp (star u) :=
    fun u => (Complex.exp_conj u).symm
  simp only [primitive, U_star, V_star, star_mul', star_neg, star_div₀, star_ofNat,
    he, ← expDiv_star, rstar]

theorem primitive_eq (b : Bool) (H : ℂ) (r : ℝ) (hq : q^2 = z) (hne : q ≠ 0) :
    primitive (S b z) z H r = 2 *
      (SeedEllipse.plain.eval H (param b z q r) - SeedEllipse.plain.eval H (param b z (-q) r)) / q := by
  rw [primitive,expDiv_eq_div _ _ _ hq hne]
  simp only [SeedEllipse.plain, SeedForward.numerator,param,value_neg]
  rw [show (1+(r:ℂ)*value b z q)*(H/2) = H/2 + (r*H/2)*value b z q by ring,
    show (1+(r:ℂ)*(U (S b z) z - q*V (S b z) z))*(H/2) =
      H/2 + (r*H/2)*(U (S b z) z - q*V (S b z) z) by ring,
    Complex.exp_add, Complex.exp_add]
  unfold value
  ring

theorem param_scale (H : ℂ) (hr : r ∈ Icc (1:ℝ) 2) : ‖(r:ℂ)*H/2‖ ≤ ‖H‖ := by
  rw [norm_div,norm_mul,Complex.norm_two,Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hr.1] : 0 ≤ r)]
  linarith only [mul_le_mul_of_nonneg_right hr.2 (norm_nonneg H)]

theorem primitive_norm (b : Bool) (z H : ℂ) (hr : r ∈ Icc (1:ℝ) 2) :
    ‖primitive (S b z) z H r‖ ≤
      2*g * ‖H‖^2 * Real.exp (H.re/2+2*g*‖H‖) := by
  have hq := Complex.sq_sqrt z
  have hm := value_norm b ((neg_sq (Complex.sqrt z)).trans hq)
  rw [value_neg] at hm
  have h := norm_expDiv_of_norm ((r:ℂ)*H/2) hq (value_norm b hq) hm
  have hp := param_scale H hr
  have hg := g_pos
  have hd := h.trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) (V_norm b z)
      (norm_nonneg _) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2*g)))
    (Real.exp_pos _).le (by positivity))
  rw [primitive,norm_mul,norm_mul,norm_neg,Complex.norm_exp,Complex.div_ofNat_re]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  rw [Real.exp_add]
  ring

end Froissart.SeedTrajectory
