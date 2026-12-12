module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform scalar estimates at the complex anchor 8 - iπ

The real-linear test re + τ im handles both edges of the sector.
The additional anchor factor occurs exactly when the zeroth mode vanishes
and the term of index one is factored out of the series.
-/

@[expose] public section

noncomputable section

open scoped Real

namespace Froissart.SeedSector

/-- d = λg and b = W(0). All endpoint cases are included. -/
structure Small (d b : ℝ) : Prop where
  nonneg : 0 ≤ d
  upper : d ≤ 1 / 500000
  base : b ∈ Set.Icc (0 : ℝ) 1

def anchor : ℂ := 8 - (π : ℂ) * Complex.I

def step (d : ℝ) : ℂ := (d : ℂ) * anchor / 2

def phase (d b : ℝ) : ℂ := Complex.exp (-(b : ℂ) * step d)

/-- The unshifted coefficients have j = 0. A first nonzero mode at
m = 1 uses j = 1 and an additional factor anchor in A. -/
def coeff (d b : ℝ) (A : ℂ) (j m : ℕ) : ℂ :=
  phase d b * A * (step d ^ m / ((m + j).factorial : ℂ))

def test (τ : ℝ) (z : ℂ) : ℝ := z.re + τ * z.im

/-- The three possible leading constants before the small phase. -/
def Allowed (A : ℂ) : Prop := A = 1 ∨ A = anchor ∨ A = anchor * anchor

variable {d b τ g lam : ℝ} {A z : ℂ}

theorem Small.of_parameters (hg : g ∈ Set.Icc (0 : ℝ) (1 / 1000000))
    (hl : lam ∈ Set.Icc (1 : ℝ) 2) (hb : b ∈ Set.Icc (0 : ℝ) 1) : Small (lam * g) b :=
  ⟨mul_nonneg (zero_le_one.trans hl.1) hg.1,
    (mul_le_mul hl.2 hg.2 hg.1 (by norm_num)).trans (by norm_num), hb⟩

theorem Small.one (h : Small d b) : d ≤ 1 := h.upper.trans (by norm_num)

theorem Small.product (h : Small d b) : d * b ≤ 1 :=
  (mul_le_of_le_one_right h.nonneg h.base.2).trans h.one

theorem test_mul_real (τ : ℝ) (z : ℂ) (x : ℝ) :
    test τ (z * (x : ℂ)) = test τ z * x := by
  simp only [test, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem test_real_mul (τ : ℝ) (x : ℝ) (z : ℂ) :
    test τ ((x : ℂ) * z) = x * test τ z := by
  rw [mul_comm, test_mul_real, mul_comm]

theorem test_sub (τ : ℝ) (z w : ℂ) : test τ (z - w) = test τ z - test τ w := by
  simp only [test, Complex.sub_re, Complex.sub_im]
  ring

theorem test_hasSum {F : ℕ → ℂ} (τ : ℝ) (h : HasSum F z) :
    HasSum (fun m => test τ (F m)) (test τ z) :=
  (Complex.hasSum_re h).add ((Complex.hasSum_im h).mul_left τ)

theorem test_abs (hτ : |τ| ≤ 1 / 100) (z : ℂ) : |test τ z| ≤ 2 * ‖z‖ := by
  rw [test, two_mul]
  refine (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hτ.trans (by norm_num))).trans
    (Complex.abs_im_le_norm _)

theorem anchor_re : anchor.re = 8 := by simp [anchor]

theorem anchor_im : anchor.im = -π := by simp [anchor]

theorem anchor_norm : ‖anchor‖ ≤ 12 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [anchor_re, anchor_im, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith [Real.pi_lt_four]

theorem allowed (hA : A = 1 ∨ A = anchor) : Allowed A :=
  hA.imp id Or.inl

theorem allowed_shift (hA : A = 1 ∨ A = anchor) : Allowed (A * anchor) := by
  rcases hA with rfl | rfl
  · exact Or.inr (Or.inl (one_mul _))
  · exact Or.inr (Or.inr rfl)

theorem Allowed.norm (hA : Allowed A) : ‖A‖ ≤ 144 := by
  rcases hA with rfl | rfl | rfl
  · rw [norm_one]; norm_num
  · exact anchor_norm.trans (by norm_num)
  · rw [norm_mul]
    exact (mul_le_mul anchor_norm anchor_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem Allowed.test_ge (hA : Allowed A) (hτ : |τ| ≤ 1 / 100) : 1 ≤ test τ A := by
  rcases hA with rfl | h
  · simp [test]
  have hr : 8 ≤ A.re := by
    rcases h with rfl | rfl
    · exact anchor_re.ge
    · rw [Complex.mul_re, anchor_re, anchor_im]
      nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have hn : ‖A‖ ≤ 144 := Allowed.norm (Or.inr h)
  have ht : |τ * A.im| ≤ 1 / 100 * 144 := by
    rw [abs_mul]
    exact mul_le_mul hτ ((Complex.abs_im_le_norm _).trans hn) (abs_nonneg _) (by norm_num)
  unfold test
  linarith only [hr, (abs_le.mp ht).1]

theorem Small.step_norm (h : Small d b) : ‖step d‖ ≤ 1 / 50000 := by
  rw [step, norm_div, norm_mul, Complex.norm_of_nonneg h.nonneg, Complex.norm_two]
  have hh := mul_le_mul h.upper anchor_norm (norm_nonneg _) (by norm_num)
  linarith only [hh]

theorem Small.phase_error (h : Small d b) : ‖phase d b - 1‖ ≤ 1 / 10000 := by
  have hn : ‖-(b : ℂ) * step d‖ ≤ 1 / 50000 := by
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg h.base.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.base.2).trans h.step_norm
  exact (Complex.norm_exp_sub_one_le (hn.trans (by norm_num))).trans (by linarith only [hn])

theorem Small.phase_norm (h : Small d b) : ‖phase d b‖ ≤ 2 := by
  have hh := norm_sub_norm_le (phase d b) 1
  rw [norm_one] at hh
  linarith only [hh, h.phase_error]

theorem Small.lead (h : Small d b) (hA : Allowed A) (hτ : |τ| ≤ 1 / 100) :
    1 / 2 ≤ test τ (phase d b * A) := by
  have he : ‖(phase d b - 1) * A‖ ≤ 1 / 10000 * 144 := by
    rw [norm_mul]
    exact mul_le_mul h.phase_error hA.norm (norm_nonneg _) (by norm_num)
  have ht := (test_abs hτ _).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [sub_mul, one_mul, test_sub] at ht
  linarith only [hA.test_ge hτ, (abs_le.mp ht).1]

theorem Small.coeff_norm (h : Small d b) (hA : Allowed A) (j m : ℕ) :
    ‖coeff d b A j m‖ ≤ 300 * (1 / 50000 : ℝ) ^ m := by
  have hf : (1 : ℝ) ≤ ((m + j).factorial : ℝ) := by
    exact_mod_cast (show 1 ≤ (m + j).factorial from Nat.factorial_pos _)
  have hn : ‖phase d b * A‖ ≤ 300 := by
    rw [norm_mul]
    exact (mul_le_mul h.phase_norm hA.norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [coeff, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  exact mul_le_mul hn ((div_le_self (by positivity) hf).trans
    (pow_le_pow_left₀ (norm_nonneg _) h.step_norm m)) (by positivity) (by norm_num)

theorem Small.coeff_test (h : Small d b) (hA : Allowed A) (hτ : |τ| ≤ 1 / 100)
    (j m : ℕ) :
    |test τ (coeff d b A j m)| ≤ 600 * (1 / 50000 : ℝ) ^ m := by
  refine (test_abs hτ _).trans ?_
  linarith only [h.coeff_norm hA j m]

theorem Small.coeff_zero (h : Small d b) (hA : Allowed A) (hτ : |τ| ≤ 1 / 100)
    {j : ℕ} (hj : j = 0 ∨ j = 1) :
    1 / 2 ≤ test τ (coeff d b A j 0) ∧ test τ (coeff d b A j 0) ≤ 600 := by
  refine ⟨?_, (le_abs_self _).trans ((h.coeff_test hA hτ j 0).trans (by norm_num))⟩
  rcases hj with rfl | rfl <;> simpa [coeff] using h.lead hA hτ

/-- Sum the linear growth of the domination constants against a fixed
dyadic share of the leading coefficient. -/
def share (a : ℝ) (m : ℕ) : ℝ := a / 2 * (1 / 2 : ℝ) ^ m

theorem share_sum (a : ℝ) : HasSum (share a) a := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (a / 2)
  rw [show a / 2 * (1 - (1 / 2 : ℝ))⁻¹ = a by ring] at h
  exact h

theorem succ_le_pow_two (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  exact_mod_cast (show n + 1 ≤ 2 ^ n from n.lt_two_pow_self)

theorem Small.coeff_share (h : Small d b) (hA : Allowed A) (hτ : |τ| ≤ 1 / 100)
    {j : ℕ} (hj : j = 0 ∨ j = 1) (m : ℕ) :
    (((m + 1 : ℕ) : ℝ) + 1) * |test τ (coeff d b A j (m + 1))| ≤
      share (test τ (coeff d b A j 0)) m := by
  unfold share
  calc
    _ ≤ (2 : ℝ) ^ (m + 1) * (600 * (1 / 50000 : ℝ) ^ (m + 1)) :=
      mul_le_mul (succ_le_pow_two _) (h.coeff_test hA hτ _ _) (abs_nonneg _) (by positivity)
    _ = 600 * (2 * (1 / 50000) : ℝ) ^ (m + 1) := by rw [mul_pow]; ring
    _ = (600 * (2 * (1 / 50000))) * (2 * (1 / 50000) : ℝ) ^ m := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul (by linarith only [(h.coeff_zero hA hτ hj).1])
      (pow_le_pow_left₀ (by norm_num) (by norm_num : 2 * (1 / 50000 : ℝ) ≤ 1 / 2) m)
      (by positivity) (by linarith only [(h.coeff_zero hA hτ hj).1])

end Froissart.SeedSector
