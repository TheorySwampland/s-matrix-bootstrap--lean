module

public import Froissart.SeedOptical
public import Froissart.SeedAverage
public import Froissart.SeedPhysicalLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two bounds for the actual direct optical integral

Near zero transfer, estimate the entire divided difference before
integration. Away from zero, take the difference of the two transforms
of the same probability measure, then use their inverse-square decay.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedDirect

open Set Real MeasureTheory
open SeedLog (L physicalH)
open SeedSheet (S a a_pos)
open SeedTrajectory

/-- One orientation of the direct term on the physical upper energy bank. -/
def direct (ν : Measure ℝ) (s : ℝ) (t : ℂ) : ℂ :=
  SeedOptical.piece ν false t (L true s + L false (4 - (s : ℂ) - t) - L false t)

theorem direct_real (ν : Measure ℝ) (s t : ℝ) :
    direct ν s t = SeedOptical.piece ν false t (physicalH s t) := by
  rw [direct, SeedLog.physicalH_eq]

variable {t s : ℝ} {z q H : ℂ}

/-- Continuity includes t = 0, where the quotient formula with denominator q
would be unusable. The regular kernel has no singularity there. -/
theorem continuousOn_direct {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : Supported ν) (s : ℝ) :
    ContinuousOn (fun t : ℝ => direct ν s t) (Icc (4 - s) 0) := by
  have hS : ContinuousOn (fun t : ℝ => S false t) (Icc (4 - s) 0) := by
    intro t ht
    have ht' : (t : ℂ).re < 19 := by rw [Complex.ofReal_re]; linarith [ht.2]
    exact ((SeedSheet.S_diff (.inl ht')).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hT : ContinuousOn (fun t : ℝ => (S false t, (t : ℂ), physicalH s t)) (Icc (4 - s) 0) :=
    hS.prodMk (Complex.continuous_ofReal.continuousOn.prodMk (SeedLog.physicalH_continuousOn s))
  have hk := (SeedOptical.kernel_diff hν).continuousOn.comp hT
    (fun t _ => regular_mk false t (physicalH s t))
  exact hk.congr fun t _ => direct_real ν s t

theorem beta_le_one (b : Bool) (ht : t ≤ 0) : ‖SeedOptical.beta b t‖ ≤ 1 := by
  have ha := a_pos
  have he : a ≤ √(19 - t) := sqrt_le_sqrt (by linarith : (19 : ℝ) ≤ 19 - t)
  rw [SeedOptical.beta_real b (by linarith : t ≤ 19), norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ 2 * a / (a + √(19 - t)) by positivity)]
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem beta_le_power (b : Bool) (ht : t < 0) :
    ‖SeedOptical.beta b t‖ ≤ (2 * a) ^ 16 / (-t) ^ 8 := by
  have ha := a_pos
  have ht₀ := neg_pos.mpr ht
  have he : √(-t) ≤ a + √(19 - t) :=
    (sqrt_le_sqrt (by linarith : -t ≤ 19 - t)).trans (le_add_of_nonneg_left ha.le)
  have hp : (√(-t)) ^ 16 = (-t) ^ 8 := by
    rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, sq_sqrt ht₀.le]
  rw [SeedOptical.beta_real b (by linarith : t ≤ 19), norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ 2 * a / (a + √(19 - t)) by positivity)]
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left
    (by positivity) (sqrt_pos.mpr ht₀) he) 16).trans_eq ?_
  rw [div_pow, hp]

/-- The transform of the chosen two-uniform average. -/
def averageExp (w : ℂ) := ∫ r, Complex.exp ((r : ℂ) * w) ∂SeedAverage.ν

private theorem averageSlope_eq (b : Bool) (z q H : ℂ) :
    SeedEllipse.averageSlope SeedEllipse.plain SeedAverage.ν (param b z q) (param b z (-q)) H =
      -(H / 2) * Complex.exp (H / 2) *
        (averageExp (value b z q * H / 2) - averageExp (value b z (-q) * H / 2)) := by
  unfold averageExp SeedEllipse.averageSlope
  rw [← integral_sub (SeedAverage.integrable _) (SeedAverage.integrable _),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have he (v : ℂ) : SeedEllipse.plain.eval H (r * v) =
      -(H / 2) * Complex.exp (H / 2) * Complex.exp (r * (v * H / 2)) := by
    simp only [SeedEllipse.plain, SeedForward.numerator]
    rw [show (1 + (r : ℂ) * v) * (H / 2) = H / 2 + r * (v * H / 2) by ring,
      Complex.exp_add]
    ring
  dsimp only [param]
  rw [he, he, mul_sub]

/-- The only division by q is confined to this nonzero-root formula. -/
theorem integral_difference (b : Bool) (H : ℂ) (hq : q ^ 2 = z) (hne : q ≠ 0) :
    SeedTrajectory.integral SeedAverage.ν (S b z, z, H) =
      -H * Complex.exp (H / 2) *
        (averageExp (value b z q * H / 2) - averageExp (value b z (-q) * H / 2)) / q := by
  rw [SeedTrajectory.integral_eq _ b H hq hne, averageSlope_eq]
  ring

def forwardCost : ℝ := 2 * g * exp (2 * (g * π))

def inverseCost (c : ℝ) : ℝ := 32 * exp (2 * (g * π)) / c ^ 2

theorem forwardCost_nonneg : 0 ≤ forwardCost := by
  have hg := g_pos
  unfold forwardCost
  positivity

theorem inverseCost_nonneg (c : ℝ) : 0 ≤ inverseCost c :=
  div_nonneg (by positivity) (sq_nonneg c)

private theorem scaled_re {v : ℂ} {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2)
    (he : (v * H / 2).re ≤ g * π) :
    ((r * H / 2) * v).re ≤ 2 * (g * π) := by
  rw [show ((r : ℂ) * H / 2) * v = r * (v * H / 2) by ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (mul_le_mul_of_nonneg_left he (zero_le_one.trans hr.1)).trans
    (mul_le_mul_of_nonneg_right hr.2 (mul_nonneg g_pos.le pi_pos.le))

/-- The uniform estimate that stays finite at the forward point. -/
theorem integral_forward_le (b : Bool) (hq : q ^ 2 = z)
    (hp : (value b z q * H / 2).re ≤ g * π)
    (hm : (value b z (-q) * H / 2).re ≤ g * π) :
    ‖SeedTrajectory.integral SeedAverage.ν (S b z, z, H)‖ ≤
      forwardCost * ‖H‖ ^ 2 * exp (H.re / 2) := by
  have hg := g_pos
  have hi : ∀ᵐ r ∂SeedAverage.ν, ‖integrand (S b z, z, H) r‖ ≤
      forwardCost * ‖H‖ ^ 2 * exp (H.re / 2) := by
    filter_upwards [SeedAverage.ae_mem] with r hr
    have hm' := scaled_re hr hm
    rw [value_neg] at hm'
    have hd := SeedEntire.norm_expDiv_of_re (U := U (S b z) z) (V := V (S b z) z)
      (w := (r : ℂ) * H / 2) hq (scaled_re hr hp) hm'
    have hd' := hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (param_scale H hr) (by norm_num : (0 : ℝ) ≤ 2))
        (V_norm b z) (norm_nonneg _) (by positivity)) (exp_pos _).le)
    change ‖primitive (S b z) z H r‖ ≤ _
    rw [primitive, norm_mul, norm_mul, norm_neg, Complex.norm_exp, Complex.div_ofNat_re]
    refine (mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq ?_
    unfold forwardCost
    ring
  simpa only [SeedTrajectory.integral, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hi

private theorem averageExp_le {w : ℂ} {R : ℝ} (hR : 0 < R) (hr : R ≤ ‖w‖)
    (he : w.re ≤ g * π) :
    ‖averageExp w‖ ≤ 16 * exp (2 * (g * π)) / R ^ 2 :=
  (SeedAverage.norm_integral_le_div_sq (mul_nonneg g_pos.le pi_pos.le) he
    (norm_pos_iff.mp (hR.trans_le hr))).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hR 2) (pow_le_pow_left₀ hR.le hr 2))

/-- Both signs have the same lower frequency bound. Averaging gains two
inverse powers before the divided difference costs a factor 1 / ‖q‖. -/
theorem integral_inverse_le (b : Bool) {c : ℝ} (hc : 0 < c)
    (hq : q ^ 2 = z) (hq₀ : 0 < ‖q‖) (hH : 0 < ‖H‖)
    (hp : (value b z q * H / 2).re ≤ g * π)
    (hm : (value b z (-q) * H / 2).re ≤ g * π)
    (hp' : c * min ‖q‖ 1 * ‖H‖ ≤ ‖value b z q * H / 2‖)
    (hm' : c * min ‖q‖ 1 * ‖H‖ ≤ ‖value b z (-q) * H / 2‖) :
    ‖SeedTrajectory.integral SeedAverage.ν (S b z, z, H)‖ ≤
      inverseCost c * exp (H.re / 2) / (‖q‖ * min ‖q‖ 1 ^ 2 * ‖H‖) := by
  have hm₀ := lt_min hq₀ zero_lt_one
  have hR := mul_pos (mul_pos hc hm₀) hH
  have hi := (norm_sub_le _ _).trans
    (add_le_add (averageExp_le hR hp' hp) (averageExp_le hR hm' hm))
  rw [integral_difference b H hq (norm_pos_iff.mp hq₀), norm_div, norm_mul, norm_mul,
    norm_neg, Complex.norm_exp, Complex.div_ofNat_re]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
    hq₀.le).trans_eq ?_
  unfold inverseCost
  field_simp
  ring

end Froissart.SeedDirect
