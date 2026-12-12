module

public import Froissart.SeedEllipse
public import Froissart.SeedLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The optical logarithm and damping factor on the crossed ellipse

The two varying logarithms are off their cuts, while the subtraction uses
the upper lip at the real energy. The optical threshold is 19. The exponent
of the damping factor is twice M with M = 8.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedEllipse

open Set Real
open scoped ComplexOrder
open SeedLog (L L_re_bound L_im_le L_analytic L_off)
open Background (root chart)

variable {s : ℝ}

/-- The analytic continuation of the crossed logarithm at fixed upper energy. -/
def crossedH (s : ℝ) (z : ℂ) : ℂ :=
  L false z + L false (4 - (s : ℂ) - z) - L true s

/-- On this strip both transfer labels can be chosen freely. The energy
logarithm always retains its upper label. -/
theorem crossedH_eq {z : ℂ} (hz : z ∈ transferStrip s 19) (a b : Bool) :
    L a z + L b (4 - (s : ℂ) - z) - L true s = crossedH s z := by
  rw [crossedH, L_off a (.inl (hz.1.trans (by norm_num))),
    L_off b (.inl (hz.2.trans (by norm_num)))]

theorem crossedH_reflect (s : ℝ) (z : ℂ) :
    crossedH s (4 - (s : ℂ) - z) = crossedH s z := by
  unfold crossedH
  rw [sub_sub_cancel, add_comm]

theorem crossedH_analytic (s : ℝ) : AnalyticOnNhd ℂ (crossedH s) (transferStrip s 19) := by
  intro z hz
  have ht := L_analytic (z := z) (.inl (hz.1.trans (by norm_num)))
  have hu := L_analytic (z := 4 - (s : ℂ) - z) (.inl (hz.2.trans (by norm_num)))
  have hw : AnalyticAt ℂ (fun w : ℂ => 4 - (s : ℂ) - w) z := by fun_prop
  unfold crossedH
  exact (ht.add (hu.comp hw)).sub (analyticAt_const (v := L true s))

/-- Imaginary part bound for all arguments, with no separation from either cut. -/
theorem crossedH_im (s : ℝ) (z : ℂ) : |(crossedH s z).im| ≤ 3 * π := by
  rw [crossedH, Complex.sub_im, Complex.add_im]
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (L_im_le false z)
      (L_im_le false (4 - (s : ℂ) - z)))) (L_im_le true s)).trans_eq (by ring))

/-- Both transfers have the same upper bound on the full ellipse. -/
theorem transfer_pair (hs : 35 / 2 ≤ s) (θ : ℝ) :
    1 + ‖ellipseTransfer s (ellipseScale s vertex) θ‖ ≤ 2 * s ∧
    1 + ‖4 - (s : ℂ) - ellipseTransfer s (ellipseScale s vertex) θ‖ ≤ 2 * s := by
  have hs₄ : 4 < s := by linarith
  have hr := zero_lt_one.trans (one_lt_ellipseScale hs₄ vertex_pos)
  rw [norm_ellipseTransfer hs₄.le hr, norm_crossed_ellipseTransfer hs₄.le hr,
    ellipseVertex_ellipseScale hs₄ vertex_pos.le]
  unfold vertex
  constructor
  · linarith only [hs, mul_le_mul_of_nonneg_left (neg_one_le_cos θ) (sub_nonneg.mpr hs₄.le)]
  · linarith only [hs, mul_le_mul_of_nonneg_left (cos_le_one θ) (sub_nonneg.mpr hs₄.le)]

private theorem L_band (hs : 35 / 2 ≤ s) (b : Bool) {z : ℂ} (hz : 1 + ‖z‖ ≤ 2 * s) :
    -log 100 ≤ (L b z).re ∧ (L b z).re ≤ log s + log 2 + log 100 := by
  have hs₀ : 0 < s := by linarith
  have h := abs_le.mp (L_re_bound b z)
  have he := log_le_log (by positivity) hz
  rw [log_mul two_ne_zero hs₀.ne'] at he
  exact ⟨by linarith only [h.1, log_nonneg (le_add_of_nonneg_right (norm_nonneg z) :
    (1 : ℝ) ≤ 1 + ‖z‖)], by linarith only [h.2, he]⟩

/-- Subtracting L(s) removes one full logarithm in the upper estimate. -/
theorem crossedH_re (hs : 35 / 2 ≤ s) (θ : ℝ) :
    |(crossedH s (ellipseTransfer s (ellipseScale s vertex) θ)).re| ≤
      log s + (2 * log 2 + 3 * log 100) := by
  have hs₀ : 0 < s := by linarith
  have h₁ := L_band hs false (transfer_pair hs θ).1
  have h₂ := L_band hs false (transfer_pair hs θ).2
  have h₃ : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le]
  have h₄ := L_band hs true (z := s) (by rw [h₃]; linarith)
  have h₅ := (abs_le.mp (L_re_bound true s)).1
  have h₆ := log_le_log hs₀ (show s ≤ 1 + ‖(s : ℂ)‖ by rw [h₃]; linarith)
  rw [crossedH, Complex.sub_re, Complex.add_re, abs_le]
  constructor
  · linarith only [h₁.1, h₂.1, h₄.2, log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · linarith only [h₁.2, h₂.2, h₅, h₆]

def logCost : ℝ := 2 * log 2 + 3 * log 100 + 3 * π

theorem crossedH_norm (hs : 35 / 2 ≤ s) (θ : ℝ) :
    ‖crossedH s (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ log s + logCost :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (crossedH_re hs θ) (crossedH_im _ _)).trans_eq (by unfold logCost; ring))

theorem crossedH_exp (hs : 35 / 2 ≤ s) (θ : ℝ) :
    exp (2 * ‖crossedH s (ellipseTransfer s (ellipseScale s vertex) θ)‖) ≤
      exp (2 * logCost) * s ^ 2 := by
  have hs₀ : 0 < s := by linarith
  calc
    _ ≤ exp (2 * logCost + (log s + log s)) :=
      exp_le_exp.mpr (by linarith only [crossedH_norm hs θ])
    _ = _ := by rw [exp_add, exp_add, exp_log hs₀, sq]

/-- Optical damping on the upper bank at threshold 19, with M = 8. -/
def beta (s : ℝ) : ℂ := (2 * (↑(√19) : ℂ) * chart 19 true s) ^ 16

theorem beta_eq (s : ℝ) :
    beta s = (2 * (↑(√19) : ℂ) / (↑(√19) + root 19 true s)) ^ 16 := by
  rw [beta, chart, div_eq_mul_inv]

theorem chart_norm {T : ℝ} (hT : 0 ≤ T) (hs : T ≤ s) :
    ‖chart T true s‖ = (√s)⁻¹ := by
  have hn := Complex.zero_le_real.mpr (sub_nonneg.mpr hs)
  have he : Complex.sqrt ((T : ℂ) - s) = Complex.I * √(s - T) := by
    rw [show (T : ℂ) - s = -((s - T : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_neg_of_nonneg hn, Complex.sqrt_of_nonneg hn, Complex.ofReal_re]
  have hroot : root T true s = -(Complex.I * √(s - T)) := by
    simp [root, he]
  have hsq : ‖(↑(√T) : ℂ) + root T true s‖ ^ 2 = s := by
    rw [Complex.sq_norm, Complex.normSq_apply, hroot]
    simp [mul_self_sqrt hT, mul_self_sqrt (sub_nonneg.mpr hs), show T + (s - T) = s by ring]
  have hp := congrArg Real.sqrt hsq
  rw [sqrt_sq (norm_nonneg _)] at hp
  rw [chart, norm_inv, hp]

theorem beta_norm (hs : 19 ≤ s) : ‖beta s‖ = (2 * √19) ^ 16 / s ^ 8 := by
  have he : (√s) ^ 16 = s ^ 8 := by
    rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, sq_sqrt (by linarith : 0 ≤ s)]
  rw [beta, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), chart_norm (by norm_num) hs, mul_pow, inv_pow,
    he, div_eq_mul_inv]

/-- The logarithmic envelope used in the manuscript is another sufficient
input for the cubic contour estimate. The new optical model has extra decay. -/
theorem log_decay_le {M g C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hm : 3 < M - g) :
    C * s ^ (-M + g) * log s ≤ C / (M - g - 3) / s ^ 3 := by
  have h := log_le_rpow_div hs.le (sub_pos.mpr hm)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C * s ^ (-M + g))).trans_eq ?_
  rw [← mul_div_assoc, mul_assoc, ← Real.rpow_add hs,
    show -M + g + (M - g - 3) = -((3 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hs.le, Real.rpow_natCast]
  ring

end Froissart.SeedEllipse
