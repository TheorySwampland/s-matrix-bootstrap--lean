module

public import Froissart.SeedLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric coordinates for the two trajectory sheets

The transfer z may be on either lip. The half-sum S of the two
inner roots never vanishes. Their difference therefore uses no branch of
the outer square root in the continuation through zero.
-/

@[expose] public section

noncomputable section

open Set
open scoped Real ComplexOrder
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedSheet

open Background (root root_re root_sq root_holder root_below)

def a : ℝ := √19
theorem a_ge : 4 ≤ a := Real.le_sqrt_of_sq_le (by norm_num)
theorem a_pos : 0 < a := by linarith [a_ge]
theorem a_sq : (a : ℂ)^2 = 19 := by
  rw [← Complex.ofReal_pow]
  norm_num [a, Real.sq_sqrt]

def arg (b : Bool) (z : ℂ) : ℂ := (a + root 19 b z) / 2
def S (b : Bool) (z : ℂ) : ℂ := Complex.sqrt (arg b z)
def R (b : Bool) (z q : ℂ) : ℂ := S b z - q / (2 * S b z)

variable {z w q : ℂ} {b : Bool}

theorem arg_re (b : Bool) (z : ℂ) : 2 ≤ (arg b z).re := by
  simp only [arg, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
  linarith [a_ge,root_re 19 b z]

theorem arg_slit (b : Bool) (z : ℂ) : arg b z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [arg_re b z]))

theorem S_sq (b : Bool) (z : ℂ) : S b z ^ 2 = arg b z := Complex.sq_sqrt _

theorem S_ge (b : Bool) (z : ℂ) : 1 ≤ (S b z).re := by
  have h := arg_re b z
  rw [← S_sq, sq, Complex.mul_re] at h
  have h' : 0 ≤ (S b z).re := Complex.sqrt_re_nonneg _
  nlinarith [sq_nonneg (S b z).im]

theorem S_ne (b : Bool) (z : ℂ) : S b z ≠ 0 := by
  intro h
  have := S_ge b z
  norm_num [h] at this

theorem S_zero (b : Bool) : S b 0 = (√a : ℂ) := by
  have h : root 19 b 0 = (a : ℂ) := by
    simpa [a] using root_below (show (0:ℝ) ≤ 19 by norm_num) b
  rw [S, arg, h, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero,
    Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr a_pos.le), Complex.ofReal_re]

theorem root19_off (b : Bool) (hz : z.re < 19 ∨ z.im ≠ 0) :
    root 19 b z = root 19 false z := by
  have hs : (19 : ℂ) - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simpa [sub_pos] using hz
  have he : Complex.sqrt (19 - star z) = star (Complex.sqrt (19 - z)) := by
    simpa [Complex.sqrt, map_ofNat] using
      Complex.conj_cpow ((19 : ℂ) - z) 2⁻¹ (Complex.slitPlane_arg_ne_pi hs)
  cases b <;> simp only [root, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_ofNat, he, star_star]

theorem S_off (b : Bool) (hz : z.re < 19 ∨ z.im ≠ 0) : S b z = S false z := by
  rw [S, arg, root19_off b hz]
  rfl

theorem S_star (b : Bool) (z : ℂ) : S (!b) (star z) = star (S b z) := by
  have ha : arg (!b) (star z) = star (arg b z) := by
    cases b <;> simp [arg, root, star_div₀]
  rw [S, ha, S]
  simpa [Complex.sqrt, map_ofNat] using
    Complex.conj_cpow (arg b z) 2⁻¹ (Complex.slitPlane_arg_ne_pi (arg_slit b z))

theorem root19_diff (hz : z.re < 19 ∨ z.im ≠ 0) :
    DifferentiableAt ℂ (root 19 false) z := by
  have hs : ((19:ℝ) : ℂ) - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simpa [sub_pos] using hz
  exact (Complex.differentiableAt_sqrt hs).comp z
    (show DifferentiableAt ℂ (fun w : ℂ => ((19:ℝ):ℂ) - w) z by fun_prop)

theorem S_diff (hz : z.re < 19 ∨ z.im ≠ 0) : DifferentiableAt ℂ (S false) z :=
  (Complex.differentiableAt_sqrt (arg_slit false z)).comp z
    (((root19_diff hz).const_add (a:ℂ)).div_const 2)

theorem S_holder (hz : OnSide b z) (hw : OnSide b w) :
    dist (S b z) (S b w) ≤ dist z w ^ ((1 : ℝ) / 2) := by
  have hs : 1 ≤ ‖S b z + S b w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re]
    linarith [S_ge b z,S_ge b w]
  rw [dist_eq_norm]
  refine (le_mul_of_one_le_left (norm_nonneg _) hs).trans ?_
  rw [← norm_mul, ← sq_sub_sq, S_sq, S_sq, arg, arg, ← sub_div,
    add_sub_add_left_eq_sub, norm_div, Complex.norm_two]
  exact (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
    (by simpa only [dist_eq_norm] using root_holder 19 hz hw)

theorem S_block : SlitBlock 1 (S false) S := by
  have off (u : ℂ) (h : ¬ OnCut u) : u.re < 19 ∨ u.im ≠ 0 := by
    by_cases hi : u.im = 0
    · exact .inl ((lt_of_not_ge (fun he => h ⟨hi,he⟩)).trans (by norm_num))
    exact .inr hi
  refine ⟨fun u h => (S_diff (off u h)).differentiableWithinAt, ?_, ?_,
    fun b u h => S_off b (off u h), 1/2, by norm_num, ?_⟩
  · intro u h
    have hu : (star u).re < 19 ∨ (star u).im ≠ 0 := by simpa using off u h
    exact (S_off true hu).symm.trans (S_star false u)
  · refine ⟨25,by norm_num,fun u _ => ?_⟩
    have hr : ‖root 19 false u‖^2 ≤ 19 + ‖u‖ := by
      rw [← norm_pow,root_sq]
      simpa using norm_sub_le (19:ℂ) u
    have hr' : ‖root 19 false u‖ ≤ 19 + ‖u‖ := by nlinarith [norm_nonneg u]
    have ha : ‖(a:ℂ)‖ ≤ 5 := by
      rw [Complex.norm_real,Real.norm_of_nonneg a_pos.le]
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    have hs : ‖S false u‖^2 ≤ (5+(19+‖u‖))/2 := by
      rw [← norm_pow,S_sq,arg,norm_div,Complex.norm_two]
      exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ha hr')) (by norm_num)
    rw [Real.rpow_one]
    nlinarith [norm_nonneg u]
  · intro b
    exact CompactHolder.of_bound zero_le_one (fun x hx y hy => by
      rw [one_mul]
      exact S_holder hx hy)

theorem shift_sq (b : Bool) (hq : q^2 = z) :
    (q / (2*S b z)) ^ 2 = ((a:ℂ) - root 19 b z) / 2 := by
  rw [div_pow, hq, mul_pow, S_sq, arg]
  have h : ((a:ℂ) + root 19 b z) ≠ 0 := by
    have h₀ : 0 < ((a:ℂ) + root 19 b z).re := by
      rw [Complex.add_re,Complex.ofReal_re]
      exact add_pos_of_pos_of_nonneg a_pos (root_re _ _ _)
    exact fun he => by simp [he] at h₀
  have h₁ : root 19 b z ^ 2 = 19-z := by simpa using root_sq 19 b z
  field_simp
  linear_combination h₁ - a_sq

theorem R_sq (b : Bool) (hq : q^2 = z) : R b z q ^ 2 = a - q := by
  rw [R, sub_sq, shift_sq b hq, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (S_ne b z)),
    S_sq, arg]
  ring

theorem R_prod (b : Bool) (hq : q^2 = z) : R b z q * R b z (-q) = root 19 b z := by
  rw [R, R, neg_div, sub_neg_eq_add, mul_comm, ← sq_sub_sq, shift_sq b hq, S_sq, arg]
  ring

private theorem first_nonneg {x y : ℂ} (hs : 0 < (x+y).re) (hp : 0 ≤ (x*y).re)
    (hi : (x^2+y^2).im = 0) : 0 ≤ x.re := by
  rw [Complex.add_re] at hs
  rw [Complex.mul_re] at hp
  simp only [sq, Complex.add_im, Complex.mul_im] at hi
  by_contra! hx
  have hy : 0 < y.re := by linarith
  have h : x.im * y.im < 0 := lt_of_le_of_lt (sub_nonneg.mp hp) (mul_neg_of_neg_of_pos hx hy)
  rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · nlinarith [mul_neg_of_neg_of_pos hx h₁, mul_neg_of_pos_of_neg hy h₂]
  · nlinarith [mul_pos_of_neg_of_neg hx h₁, mul_pos hy h₂]

theorem R_re (b : Bool) (hq : q^2 = z) : 0 ≤ (R b z q).re := by
  refine first_nonneg (y := R b z (-q)) ?_ ?_ ?_
  · rw [R,R,neg_div,sub_neg_eq_add,sub_add_add_cancel]
    rw [Complex.add_re]
    linarith [S_ge b z]
  · rw [R_prod b hq]
    exact root_re _ _ _
  · rw [R_sq b hq, R_sq b ((neg_sq q).trans hq)]
    simp

theorem R_eq_sqrt (b : Bool) (hq : q^2 = z) (hr : q.re < a) :
    R b z q = Complex.sqrt (a - q) := by
  have he := (R_sq b hq).trans (Complex.sq_sqrt ((a:ℂ) - q)).symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h|h
  · exact h
  · have hh := R_re b hq
    rw [h, Complex.neg_re] at hh
    have hc := Complex.sqrt_re_nonneg ((a:ℂ) - q)
    have h₀ : (Complex.sqrt ((a:ℂ) - q)).re = 0 := by linarith
    have h₁ := congrArg Complex.re (Complex.sq_sqrt ((a:ℂ) - q))
    rw [sq, Complex.mul_re, h₀, Complex.sub_re, Complex.ofReal_re] at h₁
    nlinarith [sq_nonneg (Complex.sqrt ((a:ℂ)-q)).im]

end Froissart.SeedSheet
