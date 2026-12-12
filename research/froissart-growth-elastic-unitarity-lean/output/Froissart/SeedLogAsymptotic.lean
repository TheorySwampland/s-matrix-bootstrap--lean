module

public import Froissart.SeedLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large arguments and the forward logarithmic profile

The estimate holds for arbitrary directions, including both real banks.
The transfer subtracted from the two energy channels is now zero.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Real Topology

namespace Froissart.SeedLog

variable {s D : ℝ}

/-- Uniformly for bounded radial translations, the logarithmic error is
at most twice the bound on the squared-modulus error divided by the radius. -/
theorem L_re_error (b : Bool) (z : ℂ) (hd : |‖z‖ - s| ≤ D) (hs : 2 * (21 + D) ≤ s) :
    |(L b z).re - Real.log s| ≤ 2 * (21 + D) / s := by
  have hD := (abs_nonneg _).trans hd
  have hs₀ : 0 < s := by linarith
  let u := ‖logArg b z‖ ^ 2
  have hu : 0 < u := sq_pos_of_pos (logArg_pos b z)
  have hu₁ : u - s ≤ 21 + D := by
    unfold u
    linarith only [(abs_le.mp (logArg_norm_sq b z)).2, (abs_le.mp hd).2]
  have hu₂ : s - u ≤ 21 + D := by
    unfold u
    linarith only [(abs_le.mp (logArg_norm_sq b z)).1, (abs_le.mp hd).1]
  have ha : Real.log u - Real.log s ≤ 2 * (21 + D) / s := by
    rw [← Real.log_div hu.ne' hs₀.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hu hs₀)).trans ?_
    rw [div_sub_one hs₀.ne']
    exact div_le_div_of_nonneg_right (by linarith) hs₀.le
  have hb : Real.log s - Real.log u ≤ 2 * (21 + D) / s := by
    rw [← Real.log_div hs₀.ne' hu.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hs₀ hu)).trans ?_
    rw [div_sub_one hu.ne']
    refine (div_le_div_of_nonneg_right hu₂ hu.le).trans ?_
    rw [div_le_div_iff₀ hu hs₀]
    have hh : s ≤ 2 * u := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 21 + D by linarith)]
  rw [L_re, abs_le]
  exact ⟨by change _ ≤ Real.log u - Real.log s; linarith only [hb], ha⟩

theorem L_re_norm_error (b : Bool) {z : ℂ} (hz : 42 ≤ ‖z‖) :
    |(L b z).re - Real.log ‖z‖| ≤ 42 / ‖z‖ := by
  have h := L_re_error (s := ‖z‖) (D := 0) b z (by simp) (by linarith)
  norm_num at h
  exact h

/-- No continuity or eventual constancy is required of the selected bank. -/
theorem L_re_limit {ι : Type*} {l : Filter ι} {f : ι → ℂ} (b : ι → Bool)
    (hf : Tendsto (fun i => ‖f i‖) l atTop) :
    Tendsto (fun i => (L (b i) (f i)).re - Real.log ‖f i‖) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (hf.const_div_atTop 42)
  filter_upwards [hf.eventually (eventually_ge_atTop 42)] with i hi
  rw [Real.norm_eq_abs]
  exact L_re_norm_error (b i) hi

theorem L_re_atTop (b : Bool) :
    Tendsto (fun t : ℝ => (L b t).re - Real.log |t|) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ‖(t : ℂ)‖) atTop atTop := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (tendsto_abs_atTop_atTop : Tendsto (fun t : ℝ => |t|) atTop atTop)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    L_re_limit (f := fun t : ℝ => (t : ℂ)) (fun _ => b) h

theorem L_re_atBot (b : Bool) :
    Tendsto (fun t : ℝ => (L b t).re - Real.log |t|) atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ‖(t : ℂ)‖) atBot atTop := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (tendsto_abs_atBot_atTop : Tendsto (fun t : ℝ => |t|) atBot atTop)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    L_re_limit (f := fun t : ℝ => (t : ℂ)) (fun _ => b) h

theorem L_zero (b : Bool) :
    L b 0 = ((2 * Real.log ((Real.sqrt 21 + Real.sqrt 20) / 2) : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_zero, sub_zero] using L_below b (by norm_num : (0 : ℝ) ≤ 20)

theorem L_re_zero_mem (b : Bool) : (L b 0).re ∈ Icc (Real.log 20) (Real.log 21) := by
  have hl := norm_sub_norm_le ((41 : ℂ) / 2)
    ((Background.root 21 b 0 - Background.root 20 b 0) ^ 2 / 4)
  rw [← logArg_sq b 0, add_zero] at hl
  simp only [norm_div, norm_pow, Complex.norm_ofNat] at hl
  have h₁ : 20 ≤ ‖logArg b 0‖ ^ 2 := by
    linarith only [hl, pow_le_one₀ (norm_nonneg _) (root_diff_le_one b 0) (n := 2)]
  have h₂ := (abs_le.mp (logArg_norm_sq b 0)).2
  rw [norm_zero, sub_zero] at h₂
  rw [L_re]
  exact ⟨Real.log_le_log (by norm_num) h₁, Real.log_le_log (by linarith) h₂⟩

theorem exp_neg_L_zero (b : Bool) :
    Real.exp (-(L b 0).re / 2) = 2 / (Real.sqrt 21 + Real.sqrt 20) := by
  let y := (Real.sqrt 21 + Real.sqrt 20) / 2
  have hy : 0 < y := by unfold y; positivity
  rw [L_zero, Complex.ofReal_re]
  change Real.exp (-(2 * Real.log y) / 2) = _
  rw [show -(2 * Real.log y) / 2 = -Real.log y by ring, Real.exp_neg, Real.exp_log hy]
  exact inv_div _ _

/-- The profile on the upper physical lip, with unshifted transfer zero. -/
def H₀ (s : ℝ) : ℂ := L true s + L false (4 - (s : ℂ)) - L false 0

theorem H₀_im (hs : 21 ≤ s) : (H₀ s).im = -π := by
  have h₀ : (L false 0).im = 0 := by rw [L_zero, Complex.ofReal_im]
  have hu : (L false (4 - (s : ℂ))).im = 0 := by
    rw [show (4 : ℂ) - s = ((4 - s : ℝ) : ℂ) by push_cast; rfl]
    exact L_im_below false (by linarith)
  rw [H₀, Complex.sub_im, Complex.add_im, L_im_above hs, hu, h₀, add_zero, sub_zero]

theorem H₀_phase (hs : 21 ≤ s) :
    H₀ s = ((H₀ s).re : ℂ) - π * Complex.I := by
  apply Complex.ext <;> simp [H₀_im hs]

theorem H₀_error (hs : 50 ≤ s) :
    |(H₀ s).re - 2 * Real.log s - (-(L false 0).re)| ≤ 100 / s := by
  have h₁ : |‖(s : ℂ)‖ - s| ≤ 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), sub_self, abs_zero]
    norm_num
  have h₂ : |‖4 - (s : ℂ)‖ - s| ≤ 4 := by
    rw [show (4 : ℂ) - s = ((4 - s : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (show 4 - s ≤ 0 by linarith)]
    rw [abs_le]
    constructor <;> linarith
  have ha := abs_le.mp (L_re_error true _ h₁ (by linarith))
  have hb := abs_le.mp (L_re_error false _ h₂ (by linarith))
  rw [H₀, Complex.sub_re, Complex.add_re, abs_le,
    show (100 : ℝ) / s = 2 * (21 + 4) / s + 2 * (21 + 4) / s by ring]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

/-- The constant term is the logarithm at zero, with no right translation. -/
theorem H₀_limit :
    Tendsto (fun s => (H₀ s).re - 2 * Real.log s) atTop (𝓝 (-(L false 0).re)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_id.const_div_atTop (100 : ℝ))
  filter_upwards [eventually_ge_atTop (50 : ℝ)] with s hs
  rw [Real.dist_eq]
  exact H₀_error hs

end Froissart.SeedLog
