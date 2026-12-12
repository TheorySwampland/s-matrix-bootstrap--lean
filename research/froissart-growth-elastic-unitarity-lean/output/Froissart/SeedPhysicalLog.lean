module

public import Froissart.SeedLogAsymptotic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The logarithm on the whole physical angular interval

A constant 8 is available from the energy coordinate at the angular
center, as needed for positive Legendre expansions. At the backward
endpoint the real part of the full combination stays bounded. Its
pointwise lower bound on the whole interval is given separately from
the stronger logarithmic estimate near the forward point.
-/

@[expose] public section

noncomputable section

open Real Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedLog

variable {s t : ℝ}

/-- The unshifted logarithm on the upper physical lip. -/
def physicalH (s t : ℝ) : ℂ :=
  L true s + L false ((4 - s - t : ℝ) : ℂ) - L false t

def physicalh (s t : ℝ) : ℝ := (physicalH s t).re

theorem physicalH_eq (s t : ℝ) :
    physicalH s t = L true s + L false (4 - (s : ℂ) - t) - L false t := by
  simp only [physicalH, Complex.ofReal_sub, Complex.ofReal_ofNat]

theorem physicalh_eq (s t : ℝ) :
    physicalh s t = (L true s).re + (L false ((4 - s - t : ℝ) : ℂ)).re - (L false t).re :=
  by rw [physicalh, physicalH, Complex.sub_re, Complex.add_re]

theorem physicalH_zero (s : ℝ) : physicalH s 0 = H₀ s := by
  rw [physicalH_eq, Complex.ofReal_zero, sub_zero, H₀]

theorem physicalH_continuous (s : ℝ) : Continuous (physicalH s) := by
  have hl : Continuous (fun t : ℝ => L false t) :=
    ((L_compactHolder false).continuousOn (by norm_num)).comp_continuous
      (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal (fun _ => by simp [OnSide])
  have hc : Continuous (fun _ : ℝ => L true s) := continuous_const
  exact (hc.add (hl.comp (show Continuous (fun t : ℝ => 4 - s - t) by fun_prop))).sub hl

theorem physicalH_continuousOn (s : ℝ) : ContinuousOn (physicalH s) (Icc (4 - s) 0) :=
  (physicalH_continuous s).continuousOn

/-- Bounds on the transfer coordinates, including zero. -/
theorem L_re_transfer (b : Bool) (ht : t ≤ 0) :
    log (20 - t) ≤ (L b t).re ∧ (L b t).re ≤ log (21 - t) := by
  have h₁ : 0 < 20 - t := by linarith
  have h₂ : 0 < 21 - t := by linarith
  have hp := Real.sqrt_pos.mpr h₁
  have hm : √(20 - t) ≤ √(21 - t) := Real.sqrt_le_sqrt (by linarith)
  have hl : √(20 - t) ≤ (√(21 - t) + √(20 - t)) / 2 := by linarith only [hm]
  have hu : (√(21 - t) + √(20 - t)) / 2 ≤ √(21 - t) := by linarith only [hm]
  have ha := Real.log_le_log hp hl
  have hb := Real.log_le_log (hp.trans_le hl) hu
  rw [Real.log_sqrt h₁.le] at ha
  rw [Real.log_sqrt h₂.le] at hb
  rw [L_below b (by linarith : t ≤ 20), Complex.ofReal_re]
  exact ⟨by linarith only [ha], by linarith only [hb]⟩

private theorem energy_floor (hs : exp 16 + 100 ≤ s) : 100 ≤ s := by
  linarith only [hs, Real.exp_pos 16]

theorem physical_log_ge (hs : exp 16 + 100 ≤ s) : 16 ≤ log s :=
  (Real.le_log_iff_exp_le (by linarith only [energy_floor hs] : 0 < s)).mpr
    (by linarith only [hs])

private theorem log_lower {a : ℝ} (hs : 100 ≤ s) (ha : s / 2 ≤ a) :
    log s - log 2 ≤ log a := by
  rw [← Real.log_div (by linarith : s ≠ 0) two_ne_zero]
  exact Real.log_le_log (by linarith) ha

private theorem log_upper {a : ℝ} (hs : 100 ≤ s) (ha : 0 < a) (hau : a ≤ s * 2) :
    log a ≤ log s + log 2 := by
  rw [← Real.log_mul (by linarith : s ≠ 0) two_ne_zero]
  exact Real.log_le_log ha hau

theorem L_re_energy (hs : 100 ≤ s) :
    log s - log 2 ≤ (L true s).re ∧ (L true s).re ≤ log s + log 2 := by
  have hm := abs_le.mp (logArg_norm_sq true (s : ℂ))
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ s)] at hm
  rw [L_re]
  exact ⟨log_lower hs (by linarith only [hs, hm.1]),
    log_upper hs (sq_pos_of_pos (logArg_pos _ _)) (by linarith only [hs, hm.2])⟩

/-- The hypothesis for angular_posLimit_of_le at the chosen reserve. -/
theorem L_re_eight (hs : exp 16 + 100 ≤ s) : 8 ≤ (L true s).re := by
  linarith only [(L_re_energy (energy_floor hs)).1, physical_log_ge hs,
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem complement_mem (ht : t ∈ Icc (4 - s) 0) : 4 - s - t ∈ Icc (4 - s) 0 :=
  ⟨by linarith only [ht.2], by linarith only [ht.1]⟩

private theorem transfer_band (hs : 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    2 * log 2 ≤ (L false t).re ∧ (L false t).re ≤ log s + log 2 := by
  have h := L_re_transfer false ht.2
  have hl := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^2)
    (show (2 : ℝ)^2 ≤ 20 - t by linarith only [ht.2])
  rw [Real.log_pow, Nat.cast_two] at hl
  exact ⟨hl.trans h.1, h.2.trans (log_upper hs (by linarith only [ht.2])
    (by linarith only [ht.1, hs]))⟩

theorem physicalH_im (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    (physicalH s t).im = -π := by
  have hs' := energy_floor hs
  rw [physicalH, Complex.sub_im, Complex.add_im, L_im_above (by linarith : 21 ≤ s),
    L_im_below false (by linarith only [ht.1] : 4 - s - t ≤ 20),
    L_im_below false (by linarith only [ht.2] : t ≤ 20), add_zero, sub_zero]

theorem physicalH_phase (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    physicalH s t = (physicalh s t : ℂ) - π * Complex.I := by
  apply Complex.ext <;> simp [physicalh, physicalH_im hs ht]

/-- At the backward endpoint the unsubtracted transfer can be zero.
The exact one-sided logarithm estimates suffice for a uniform reserve of 2. -/
theorem two_le_physicalh (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    2 ≤ physicalh s t := by
  have h := energy_floor hs
  have hm := (abs_le.mp (logArg_norm_sq true (s : ℂ))).1
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ s)] at hm
  have he : log (s - 21) ≤ (L true s).re := by
    rw [L_re]
    exact Real.log_le_log (by linarith only [h]) (by linarith only [hm])
  have hu := (complement_mem ht).2
  have hb := (Real.log_le_log (by norm_num : 0 < (20 : ℝ))
    (show 20 ≤ 20 - (4 - s - t) by linarith only [hu])).trans (L_re_transfer false hu).1
  have h₃ : 1 ≤ log 3 :=
    (Real.le_log_iff_exp_le (by norm_num : 0 < (3 : ℝ))).mpr Real.exp_one_lt_three.le
  have h₉ : 2 ≤ log ((3 : ℝ)^2) := by
    rw [Real.log_pow, Nat.cast_two]
    linarith only [h₃]
  have ht₀ : 0 < 21 - t := by linarith only [ht.2]
  have hratio : log ((3 : ℝ)^2) + log (21 - t) ≤ log (s - 21) + log 20 := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ)^2 ≠ 0) ht₀.ne',
      ← Real.log_mul (by linarith : s - 21 ≠ 0) (by norm_num : (20 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith only [h, ht.1])
  rw [physicalh_eq]
  linarith only [he, hb, (L_re_transfer false ht.2).2, h₉, hratio]

theorem physicalh_nonneg (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    0 ≤ physicalh s t :=
  (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_physicalh hs ht)

theorem physicalh_le (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    physicalh s t ≤ 2 * log s := by
  have h := energy_floor hs
  rw [physicalh_eq]
  linarith only [(L_re_energy h).2, (transfer_band h (complement_mem ht)).2,
    (transfer_band h ht).1]

/-- In the forward strip, both unsubtracted channels have logarithmic size. -/
theorem log_le_physicalh (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0)
    (hnear : -t ≤ 1) : log s ≤ physicalh s t := by
  have h := energy_floor hs
  have hu := (log_lower h (show s / 2 ≤ 20 - (4 - s - t) by linarith only [h, hnear])).trans
    (L_re_transfer false (complement_mem ht).2).1
  have ht' := (L_re_transfer false ht.2).2.trans
    (Real.log_le_log (by linarith only [ht.2] : 0 < 21 - t)
      (show 21 - t ≤ s / 4 by linarith only [h, hnear]))
  rw [Real.log_div (by linarith : s ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_two] at ht'
  rw [physicalh_eq]
  linarith only [(L_re_energy h).1, hu, ht']

theorem log_le_physicalH_norm (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0)
    (hnear : -t ≤ 1) : log s ≤ ‖physicalH s t‖ :=
  (log_le_physicalh hs ht hnear).trans (Complex.re_le_norm _)

theorem physicalH_norm_le (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    ‖physicalH s t‖ ≤ 3 * log s := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |physicalh s t| + |(physicalH s t).im| ≤ 3 * log s
  rw [abs_of_nonneg (physicalh_nonneg hs ht),
    physicalH_im hs ht, abs_neg, abs_of_pos Real.pi_pos]
  change physicalh s t + π ≤ 3 * log s
  linarith only [physicalh_le hs ht, physical_log_ge hs, Real.pi_le_four]

theorem exp_physicalh_half_le (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    exp (physicalh s t / 2) ≤ s :=
  (Real.le_log_iff_exp_le (by linarith only [energy_floor hs] : 0 < s)).mp
    (by linarith only [physicalh_le hs ht])

end Froissart.SeedLog
