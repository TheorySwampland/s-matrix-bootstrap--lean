module

public import Froissart.SeedOptical
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-radius estimates for the optical kernel

The center is (S b v, v). The two complex arguments s and z vary
independently. A square root near q is chosen only for each estimate.
No continuous square root of z is required on the polydisk.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedNeighborhood

open SeedSheet SeedTrajectory SeedOptical SeedEntire

variable {b : Bool} {v s z q : ℂ}

/-- The positive real part of the inner argument leaves a full unit
between the perturbed denominator and zero. -/
theorem S_lower (b : Bool) (v : ℂ) : 5 / 4 ≤ ‖S b v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_pow, S_sq]
  exact (show (5 / 4 : ℝ) ^ 2 ≤ 2 by norm_num).trans
    ((arg_re b v).trans (Complex.re_le_norm _))

theorem S_le (hs : dist s (S b v) ≤ 1 / 4) : ‖S b v‖ ≤ ‖s‖ + 1 / 4 := by
  rw [dist_comm, dist_eq_norm] at hs
  linarith only [(norm_sub_norm_le _ _).trans hs]

theorem one_le_norm_s (hs : dist s (S b v) ≤ 1 / 4) : 1 ≤ ‖s‖ := by
  linarith only [S_lower b v, S_le hs]

theorem s_ne (hs : dist s (S b v) ≤ 1 / 4) : s ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_s hs))

private theorem sub_le_add {r : ℂ} (hr : 0 ≤ r.re) :
    ‖(a : ℂ) - r‖ ≤ ‖(a : ℂ) + r‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  linarith only [mul_nonneg a_pos.le hr]

theorem shift_norm (b : Bool) (hq : q ^ 2 = v) :
    ‖q / (2 * S b v)‖ ≤ ‖S b v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_pow, shift_sq b hq, ← norm_pow, S_sq, arg, norm_div, norm_div]
  exact div_le_div_of_nonneg_right (sub_le_add (Background.root_re 19 b v))
    (norm_nonneg _)

theorem root_norm (b : Bool) (hq : q ^ 2 = v) : ‖q‖ ≤ 2 * ‖S b v‖ ^ 2 := by
  have ht := shift_norm b hq
  rw [norm_div, norm_mul, Complex.norm_two] at ht
  have hpos : 0 < 2 * ‖S b v‖ := mul_pos zero_lt_two (norm_pos_iff.mpr (S_ne b v))
  exact ((div_le_iff₀ hpos).mp ht).trans_eq (by ring)

theorem coord_norm (b : Bool) (v : ℂ) : ‖v‖ ≤ 4 * ‖S b v‖ ^ 4 := by
  calc
    _ = ‖Complex.sqrt v‖ ^ 2 := by rw [← norm_pow, Complex.sq_sqrt]
    _ ≤ (2 * ‖S b v‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (root_norm b (Complex.sq_sqrt v)) _
    _ = _ := by ring

theorem coord_le (hs : dist s (S b v) ≤ 1 / 4) : 1 + ‖v‖ ≤ 65 * ‖s‖ ^ 4 := by
  have hs₁ := one_le_norm_s hs
  have hh : ‖S b v‖ ≤ 2 * ‖s‖ := by linarith only [S_le hs, hs₁]
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) hh 4
  rw [mul_pow] at h₄
  linarith only [coord_norm b v, h₄, one_le_pow₀ (n := 4) hs₁]

/-- The full sixteenth power of a/s² permits any integer decay order up to eight. -/
theorem damp_le_pow (hs : dist s (S b v) ≤ 1 / 4) {m : ℕ} (hm : m ≤ 8) :
    ‖damp s‖ ≤ (a ^ 16 * (65 : ℝ) ^ m) / (1 + ‖v‖) ^ m := by
  have hs₁ := one_le_norm_s hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hp : (1 + ‖v‖) ^ m ≤ 65 ^ m * (‖s‖ ^ 2) ^ 16 := by
    calc
      _ ≤ (65 * ‖s‖ ^ 4) ^ m := pow_le_pow_left₀ (by positivity) (coord_le hs) _
      _ = 65 ^ m * ‖s‖ ^ (4 * m) := by rw [mul_pow, ← pow_mul]
      _ ≤ 65 ^ m * ‖s‖ ^ (2 * 16) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs₁ (Nat.mul_le_mul_left 4 hm))
          (by positivity)
      _ = _ := by rw [pow_mul]
  rw [damp, norm_pow, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg a_pos.le, div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

def K : ℝ := a ^ 16 * 65 ^ 2

theorem K_pos : 0 < K := by
  have := a_pos
  unfold K
  positivity

theorem damp_le (hs : dist s (S b v) ≤ 1 / 4) :
    ‖damp s‖ ≤ K / (1 + ‖v‖) ^ 2 :=
  damp_le_pow hs (by decide : (2 : ℕ) ≤ 8)

theorem beta_le (b : Bool) (v : ℂ) :
    ‖beta b v‖ ≤ K / (1 + ‖v‖) ^ 2 :=
  damp_le (show dist (S b v) (S b v) ≤ 1 / 4 by rw [dist_self]; norm_num)

/-- The two possible signs cover the disk, even when it contains zero. -/
theorem nearby_root (hz : dist z v ≤ 1 / 4) (hq : q ^ 2 = z) :
    ∃ p : ℂ, p ^ 2 = v ∧ ‖q - p‖ ≤ 1 / 2 := by
  let p := Complex.sqrt v
  have hp : p ^ 2 = v := Complex.sq_sqrt v
  have h : ‖q + p‖ * ‖q - p‖ ≤ 1 / 4 := by
    rw [← norm_mul, ← sq_sub_sq, hq, hp, ← dist_eq_norm]
    exact hz
  by_cases ht : ‖q - p‖ ≤ 1 / 2
  · exact ⟨p, hp, ht⟩
  refine ⟨-p, (neg_sq p).trans hp, ?_⟩
  rw [sub_neg_eq_add]
  by_contra! hu
  have hpos : 0 < ‖q - p‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans (not_le.mp ht)
  linarith only [h, mul_lt_mul_of_pos_right hu hpos, not_le.mp ht]

theorem shift_diff (hs : dist s (S b v) ≤ 1 / 4)
    {p : ℂ} (hp : p ^ 2 = v) (ht : ‖q - p‖ ≤ 1 / 2) :
    ‖q / (2 * s) - p / (2 * S b v)‖ ≤ 1 := by
  have he : q / (2 * s) - p / (2 * S b v) =
      ((q - p) / 2 - (s - S b v) * (p / (2 * S b v))) / s := by
    have h₀ := s_ne hs
    have h₁ := S_ne b v
    field_simp
    ring
  have hs₀ : ‖s - S b v‖ ≤ 1 / 4 := by rwa [← dist_eq_norm]
  have hm := mul_le_mul hs₀ (shift_norm b hp) (norm_nonneg _) (by norm_num)
  rw [he, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (s_ne hs))).mpr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_two, norm_mul]
  linarith only [ht, hm, S_le hs, one_le_norm_s hs]

theorem shift_re (hs : dist s (S b v) ≤ 1 / 4) (hz : dist z v ≤ 1 / 4)
    (hq : q ^ 2 = z) : (q / (2 * s)).re ≤ s.re + 2 := by
  obtain ⟨p, hp, ht⟩ := nearby_root hz hq
  have h₁ := (Complex.re_le_norm _).trans (shift_diff hs hp ht)
  have h₂ := R_re b hp
  have h₃ : (S b v - s).re ≤ 1 / 4 :=
    (Complex.re_le_norm _).trans (by rwa [← dist_eq_norm, dist_comm])
  rw [Complex.sub_re] at h₁ h₃
  rw [R, Complex.sub_re] at h₂
  linarith only [h₁, h₂, h₃]

theorem shift_abs_re (hs : dist s (S b v) ≤ 1 / 4) (hz : dist z v ≤ 1 / 4)
    (hq : q ^ 2 = z) : |(q / (2 * s)).re| ≤ s.re + 2 := by
  have hn := shift_re hs hz ((neg_sq q).trans hq)
  rw [neg_div, Complex.neg_re] at hn
  exact abs_le.mpr ⟨by linarith only [hn], shift_re hs hz hq⟩

private theorem exp_two_le : Real.exp 2 ≤ 9 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  exact (mul_self_le_mul_self (Real.exp_pos _).le Real.exp_one_lt_three.le).trans_eq
    (by norm_num)

theorem V_le (hs : dist s (S b v) ≤ 1 / 4) (hz : dist z v ≤ 1 / 4) :
    ‖V s z‖ ≤ 10 * g := by
  have hq := Complex.sq_sqrt z
  rw [V, norm_mul, Complex.norm_real, Real.norm_of_nonneg g_pos.le, mul_comm 10 g]
  apply mul_le_mul_of_nonneg_left _ g_pos.le
  refine (norm_slope_le s hq).trans ?_
  refine (div_le_self (Real.exp_pos _).le (by linarith only [one_le_norm_s hs])).trans ?_
  exact (Real.exp_le_exp.mpr (show -s.re + |(Complex.sqrt z / (2 * s)).re| ≤ 2 by
    linarith only [shift_abs_re hs hz hq])).trans (exp_two_le.trans (by norm_num))

theorem value_le (hs : dist s (S b v) ≤ 1 / 4) (hz : dist z v ≤ 1 / 4)
    (hq : q ^ 2 = z) : ‖U s z + q * V s z‖ ≤ 10 * g := by
  have he : U s z + q * V s z =
      (g : ℂ) * (Complex.exp (-(s - q / (2 * s))) - (base : ℂ)) := by
    rw [exp_neg_sub s hq, U, V]
    ring
  have he₁ : ‖Complex.exp (-(s - q / (2 * s)))‖ ≤ 9 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.sub_re]
    exact (Real.exp_le_exp.mpr (show -(s.re - (q / (2 * s)).re) ≤ 2 by
      linarith only [shift_re hs hz hq])).trans exp_two_le
  have he₂ : ‖(base : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg base_pos.le]
    exact base_le
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg g_pos.le, mul_comm 10 g]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add he₁ he₂).trans_eq (by norm_num))) g_pos.le

theorem expDiv_le (hs : dist s (S b v) ≤ 1 / 4) (hz : dist z v ≤ 1 / 4)
    (w : ℂ) :
    ‖expDiv (U s z) (V s z) w z‖ ≤
      2 * ‖w‖ * (10 * g) * Real.exp (‖w‖ * (10 * g)) := by
  have hq := Complex.sq_sqrt z
  have hn := value_le hs hz ((neg_sq _).trans hq)
  rw [neg_mul, ← sub_eq_add_neg] at hn
  refine (norm_expDiv_of_norm w hq (value_le hs hz hq) hn).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (V_le hs hz) (by positivity)) (Real.exp_pos _).le

end Froissart.SeedNeighborhood
