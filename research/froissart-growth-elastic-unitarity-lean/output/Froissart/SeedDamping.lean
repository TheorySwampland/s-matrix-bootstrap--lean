module

public import Froissart.SeedLevyBase
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imaginary-axis bounds for the exponential square-root trajectory

The principal root gives a uniform real-part gap away from zero. Near
zero we use the nonzero derivative to control the full complex norm.
Both estimates are independent of the sign of the frequency.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedDamping

open SeedLevy Set Filter
open scoped Real Topology

variable {a g δ w : ℝ}

/-- Real part of the principal root at a − i w. -/
def height (a w : ℝ) := √((√(a ^ 2 + w ^ 2) + a) / 2)

theorem root_re (a w : ℝ) :
    (Complex.sqrt ((a : ℂ) - iw w)).re = height a w := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re, Complex.norm_eq_sqrt_sq_add_sq]
  simp [height, iw]

theorem height_mono (a : ℝ) (hw : |δ| ≤ |w|) : height a δ ≤ height a w :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.mpr hw))) le_rfl)
    (by norm_num))

theorem height_zero (ha : 0 ≤ a) : height a 0 = √a := by
  rw [height, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq ha, add_self_div_two]

theorem height_gt (ha : 0 ≤ a) (hw : w ≠ 0) : √a < height a w := by
  have h : a < √(a ^ 2 + w ^ 2) :=
    Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_ne_zero hw))
  exact Real.sqrt_lt_sqrt ha (by linarith only [h])

theorem W_zero (ha : 0 ≤ a) : W a 0 = (Real.exp (-√a) : ℂ) := by
  simpa only [pow_one, Nat.cast_one, neg_one_mul] using W_pow_zero ha 1

theorem norm_W (a w : ℝ) : ‖W a (iw w)‖ = Real.exp (-height a w) := by
  rw [W, Complex.norm_exp, Complex.neg_re, root_re]

theorem norm_W_le (a : ℝ) (hw : |δ| ≤ |w|) :
    ‖W a (iw w)‖ ≤ Real.exp (-height a δ) := by
  rw [norm_W, Real.exp_le_exp]
  exact neg_le_neg (height_mono a hw)

/-- Uniform real-part gap on |w| ≥ |δ|. -/
def gap (g a δ : ℝ) := g * (Real.exp (-√a) - Real.exp (-height a δ))

theorem gap_pos (ha : 0 ≤ a) (hg : 0 < g) (hδ : 0 < δ) :
    0 < gap g a δ :=
  mul_pos hg (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg (height_gt ha hδ.ne'))))

theorem gap_zero (g : ℝ) (ha : 0 ≤ a) : gap g a 0 = 0 := by
  rw [gap, height_zero ha, sub_self, mul_zero]

theorem re_le_gap (ha : 0 ≤ a) (hg : 0 ≤ g) (hw : |δ| ≤ |w|) :
    (trajectory g a (iw w)).re ≤ -gap g a δ := by
  rw [trajectory, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, W_zero ha, Complex.ofReal_re]
  calc
    _ ≤ g * (Real.exp (-height a δ) - Real.exp (-√a)) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub ((Complex.re_le_norm _).trans (norm_W_le a hw)) le_rfl) hg
    _ = -gap g a δ := by unfold gap; ring

theorem re_le (ha : 0 ≤ a) (hg : 0 ≤ g) (w : ℝ) :
    (trajectory g a (iw w)).re ≤ 0 := by
  simpa only [gap_zero g ha, neg_zero] using
    re_le_gap ha hg (show |(0:ℝ)| ≤ |w| by rw [abs_zero]; exact abs_nonneg _)

theorem norm_le (ha : 0 ≤ a) (hg : 0 ≤ g) (w : ℝ) :
    ‖trajectory g a (iw w)‖ ≤ 2 * g := by
  have h₀ : ‖W a 0‖ ≤ 1 := by
    rw [W_zero ha, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hw : ‖W a (iw w)‖ ≤ 1 := by
    rw [norm_W, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  rw [trajectory, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg, mul_comm 2 g]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (by linarith only [h₀, hw])) hg

theorem gap_le (ha : 0 ≤ a) (hg : 0 ≤ g) (hw : |δ| ≤ |w|) :
    gap g a δ ≤ ‖trajectory g a (iw w)‖ := by
  have ht := (neg_le_abs (trajectory g a (iw w)).re).trans (Complex.abs_re_le_norm _)
  linarith only [re_le_gap ha hg hw, ht]

/-- The lower estimate including the center of the disk. -/
theorem lower_near_zero {f : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt f d 0)
    (h₀ : f 0 = 0) (hd₀ : d ≠ 0) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → ‖d‖ / 2 * ‖z‖ ≤ ‖f z‖ := by
  have hs : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖d‖ / 2 < ‖z⁻¹ • (f (0 + z) - f 0)‖ :=
    hd.tendsto_slope_zero.norm.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hd₀)))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hs)
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  by_cases hz₀ : z = 0
  · simp [hz₀, h₀]
  have ht := h (show dist z 0 < δ by rwa [dist_zero_right]) hz₀
  rw [zero_add, h₀, sub_zero, norm_smul, norm_inv, inv_mul_eq_div] at ht
  exact ((lt_div_iff₀ (norm_pos_iff.mpr hz₀)).mp ht).le

theorem norm_iw (w : ℝ) : ‖iw w‖ = |w| := by
  rw [iw, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem iw_neg (w : ℝ) : iw (-w) = -iw w := by simp [iw]

theorem exists_lower (ha : 0 < a) (hg : 0 < g) :
    ∃ c > 0, ∀ w : ℝ, c * min |w| 1 ≤ ‖trajectory g a (iw w)‖ := by
  let d : ℂ := ((g * Real.exp (-√a) / (2 * √a) : ℝ) : ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  obtain ⟨δ, hδ, h⟩ := lower_near_zero (trajectory_deriv g ha) (by simp [trajectory]) hd
  have hc : 0 < min (‖d‖ / 2) (gap g a δ) :=
    lt_min (half_pos (norm_pos_iff.mpr hd)) (gap_pos ha.le hg hδ)
  refine ⟨_, hc, ?_⟩
  intro w
  by_cases hw : |w| < δ
  · have ht := h (iw w) (by rwa [norm_iw])
    rw [norm_iw] at ht
    exact (mul_le_mul (min_le_left (‖d‖ / 2) (gap g a δ)) (min_le_left |w| 1)
      (le_min (abs_nonneg _) zero_le_one) (by positivity)).trans ht
  · exact (mul_le_of_le_one_right hc.le (min_le_right _ _)).trans
      ((min_le_right _ _).trans
        (gap_le ha.le hg.le (show |δ| ≤ |w| by rw [abs_of_pos hδ]; exact le_of_not_gt hw)))

/-- A single constant works on the two sheets, also for w = 0 or H = 0. -/
theorem exists_product_lower (ha : 0 < a) (hg : 0 < g) :
    ∃ c > 0, ∀ (w : ℝ) (H : ℂ),
      c * min |w| 1 * ‖H‖ ≤ ‖trajectory g a (iw w) * H / 2‖ ∧
      c * min |w| 1 * ‖H‖ ≤ ‖trajectory g a (-iw w) * H / 2‖ := by
  obtain ⟨c, hc, h⟩ := exists_lower ha hg
  have hp (w : ℝ) (H : ℂ) :
      c / 2 * min |w| 1 * ‖H‖ ≤ ‖trajectory g a (iw w) * H / 2‖ := by
    rw [norm_div, norm_mul, Complex.norm_two]
    linarith only [mul_le_mul_of_nonneg_right (h w) (norm_nonneg H)]
  refine ⟨c / 2, half_pos hc, fun w H => ⟨hp w H, ?_⟩⟩
  simpa only [iw_neg, abs_neg] using hp (-w) H

/-- The loss from the imaginary part stays bounded throughout the closed strip. -/
theorem product_re_le_gap (ha : 0 ≤ a) (hg : 0 ≤ g) (hw : |δ| ≤ |w|)
    {H : ℂ} (hH : 0 ≤ H.re) (hπ : |H.im| ≤ π) :
    (trajectory g a (iw w) * H / 2).re ≤ g * π - gap g a δ * H.re / 2 := by
  have him := (Complex.abs_im_le_norm _).trans (norm_le ha hg w)
  have h₁ := mul_le_mul_of_nonneg_right (re_le_gap ha hg hw) hH
  have h₂ : -((trajectory g a (iw w)).im * H.im) ≤ 2 * g * π := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul him hπ (abs_nonneg _) (by positivity)
  rw [Complex.div_ofNat_re, Complex.mul_re]
  linarith only [h₁, h₂]

theorem product_re_le (ha : 0 ≤ a) (hg : 0 ≤ g) (w : ℝ)
    {H : ℂ} (hH : 0 ≤ H.re) (hπ : |H.im| ≤ π) :
    (trajectory g a (iw w) * H / 2).re ≤ g * π := by
  simpa only [gap_zero g ha, zero_mul, zero_div, sub_zero] using
    product_re_le_gap ha hg (show |(0:ℝ)| ≤ |w| by rw [abs_zero]; exact abs_nonneg _) hH hπ

theorem scaled_re_le (ha : 0 ≤ a) (hg : 0 ≤ g) (w : ℝ)
    {H : ℂ} (hH : 0 ≤ H.re) (hπ : |H.im| ≤ π) {l : ℝ} (hl : l ∈ Icc 1 2) :
    ((l : ℂ) * trajectory g a (iw w) * H / 2).re ≤ 2 * g * π := by
  rw [mul_assoc, mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_assoc 2 g π]
  exact (mul_le_mul_of_nonneg_left (product_re_le ha hg w hH hπ)
    (zero_le_one.trans hl.1)).trans (mul_le_mul_of_nonneg_right hl.2 (by positivity))

theorem physical_re_le (ha : 0 ≤ a) (hg : 0 ≤ g) (w : ℝ)
    {h l : ℝ} (hh : 0 ≤ h) (hl : l ∈ Icc 1 2) :
    ((l : ℂ) * trajectory g a (iw w) * ((h : ℂ) - (π : ℂ) * Complex.I) / 2).re ≤
      2 * g * π := by
  refine scaled_re_le ha hg w ?_ ?_ hl
  · simpa using hh
  · simp [abs_of_pos Real.pi_pos]

end Froissart.SeedDamping
