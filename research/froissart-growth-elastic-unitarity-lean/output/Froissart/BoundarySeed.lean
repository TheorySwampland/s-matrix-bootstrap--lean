/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Froissart.BoundaryPair
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delayed single-cut background

The first three square-root lemmas are extracted from TauCeti e0c9948c,
TauCeti/Analysis/Complex/Sqrt.lean, lines 51–54 and 135–144. Their proofs
are unchanged. See vendor/TauCeti.LICENSE. The signed charts, estimates and
three-channel application below concern the background G in the delayed seed.
-/

@[expose] public section

noncomputable section

namespace Complex

/-- The square of the principal square root is the original complex number. -/
@[simp]
theorem sq_sqrt (z : ℂ) : sqrt z ^ 2 = z :=
  cpow_ofNat_inv_pow z 2

/-- The principal square root has nonnegative real part. -/
@[simp]
theorem sqrt_re_nonneg (z : ℂ) : 0 ≤ (sqrt z).re := by
  rw [sqrt, cpow_inv_two_re]
  positivity

/-- The principal square root has nonnegative imaginary part when the input does. -/
theorem sqrt_im_nonneg {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (sqrt z).im := by
  rw [sqrt, cpow_inv_two_im_eq_sqrt h]
  exact Real.sqrt_nonneg _

end Complex

namespace Froissart.Background

open Set Filter
open scoped Topology ComplexConjugate ComplexOrder
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {T : ℝ}

/-- On the upper lip of z the square root must be approached from below. -/
def root (T : ℝ) (b : Bool) (z : ℂ) : ℂ :=
  if b then star (Complex.sqrt (T - star z)) else Complex.sqrt (T - z)

def profile (T : ℝ) (z : ℂ) : ℂ := (Real.sqrt T + Complex.sqrt (T - z))⁻¹

def chart (T : ℝ) (b : Bool) (z : ℂ) : ℂ := (Real.sqrt T + root T b z)⁻¹

theorem slit (hT : 4 ≤ T) {z : ℂ} (hz : ¬ OnCut z) :
    (T : ℂ) - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    neg_ne_zero]
  by_cases hi : z.im = 0
  · exact Or.inl (sub_pos.mpr ((lt_of_not_ge fun h ↦ hz ⟨hi, h⟩).trans_le hT))
  · exact Or.inr hi

theorem sqrt_star (hT : 4 ≤ T) {z : ℂ} (hz : ¬ OnCut z) :
    Complex.sqrt (T - star z) = star (Complex.sqrt (T - z)) := by
  simpa [Complex.sqrt, map_ofNat] using
    Complex.conj_cpow ((T : ℂ) - z) 2⁻¹ (Complex.slitPlane_arg_ne_pi (slit hT hz))

theorem root_sq (T : ℝ) (b : Bool) (z : ℂ) : root T b z ^ 2 = T - z := by
  cases b
  · exact Complex.sq_sqrt _
  · change star (Complex.sqrt (T - star z)) ^ 2 = _
    rw [← star_pow, Complex.sq_sqrt, star_sub, star_star]
    simp

theorem root_re (T : ℝ) (b : Bool) (z : ℂ) : 0 ≤ (root T b z).re := by
  cases b <;> simp [root]

theorem root_side (T : ℝ) {b : Bool} {z : ℂ} (hz : OnSide b z) :
    OnSide (!b) (root T b z) := by
  cases b
  · exact Complex.sqrt_im_nonneg (z := T - z) (by
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
      exact neg_nonneg.mpr hz)
  · have hi : 0 ≤ (Complex.sqrt (T - star z)).im :=
      Complex.sqrt_im_nonneg (by simpa using (show 0 ≤ z.im from hz))
    simpa [root, OnSide] using hi

theorem root_diff_le_sum (U V : ℝ) {b : Bool} {z w : ℂ} (hz : OnSide b z) (hw : OnSide b w) :
    ‖root U b z - root V b w‖ ≤ ‖root U b z + root V b w‖ := by
  have hi : 0 ≤ (root U b z).im * (root V b w).im := by
    cases b
    · exact mul_nonneg (root_side U hz) (root_side V hw)
    · exact mul_nonneg_of_nonpos_of_nonpos (root_side U hz) (root_side V hw)
  have hr := mul_nonneg (root_re U b z) (root_re V b w)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im]
  linarith only [hr, hi]

/-- The two roots lie in one closed quadrant, so the sum dominates the
difference in norm. The argument includes a root equal to zero. -/
theorem root_holder (T : ℝ) {b : Bool} {z w : ℂ} (hz : OnSide b z) (hw : OnSide b w) :
    dist (root T b z) (root T b w) ≤ dist z w ^ ((1 : ℝ) / 2) := by
  have hq := root_diff_le_sum T T hz hw
  rw [← Real.sqrt_eq_rpow, dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ‖root T b z + root T b w‖ * ‖root T b z - root T b w‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    _ = dist z w := by
      rw [← norm_mul, ← sq_sub_sq, root_sq, root_sq, sub_sub_sub_cancel_left, norm_sub_rev,
        dist_eq_norm]

theorem denom_ge (hT : 4 ≤ T) (b : Bool) (z : ℂ) :
    1 ≤ ‖(Real.sqrt T : ℂ) + root T b z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.ofReal_re]
  exact (Real.one_le_sqrt.mpr (by linarith : 1 ≤ T)).trans
    (le_add_of_nonneg_right (root_re T b z))

theorem chart_holder (hT : 4 ≤ T) {b : Bool} {z w : ℂ} (hz : OnSide b z) (hw : OnSide b w) :
    dist (chart T b z) (chart T b w) ≤ dist z w ^ ((1 : ℝ) / 2) := by
  have h₁ := denom_ge hT b z
  have h₂ := denom_ge hT b w
  rw [chart, chart, dist_inv_inv₀ (norm_pos_iff.mp (zero_lt_one.trans_le h₁))
    (norm_pos_iff.mp (zero_lt_one.trans_le h₂)), dist_add_left]
  exact (div_le_self dist_nonneg (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans
    (root_holder T hz hw)

theorem block (hT : 4 ≤ T) : SlitBlock 0 (profile T) (chart T) := by
  refine ⟨?_, ?_, ⟨1, zero_le_one, ?_⟩, ?_, 1 / 2, by norm_num, ?_⟩
  · have hs := Complex.differentiableOn_sqrt.comp
      (show DifferentiableOn ℂ (fun z : ℂ ↦ T - z) {z | ¬ OnCut z} by fun_prop)
      (fun _ hz ↦ slit hT hz)
    exact (hs.const_add (Real.sqrt T : ℂ)).inv
      (fun z _ ↦ norm_pos_iff.mp (zero_lt_one.trans_le (denom_ge hT false z)))
  · intro z hz
    simp only [profile, sqrt_star hT hz, star_inv₀, star_add]
    simp
  · intro z _
    simp only [profile, norm_inv, Real.rpow_zero, mul_one]
    exact inv_le_one_of_one_le₀ (denom_ge hT false z)
  · intro b z hz
    cases b
    · rfl
    · simp only [chart, profile, root, ite_true, sqrt_star hT hz, star_star]
  · intro b
    exact CompactHolder.of_bound zero_le_one (fun _ hz _ hw ↦ by
      rw [one_mul]; exact chart_holder hT hz hw)

theorem product_block (hT : 4 ≤ T) :
    AnalyticBlock 0 (channelProduct (profile T)) (channelProductBanks (chart T)) := by
  simpa only [zero_add] using (block hT).channelProductBlock le_rfl

/-- The real profile at and below the delayed threshold. -/
def realProfile (T s : ℝ) : ℝ := (Real.sqrt T + Real.sqrt (T - s))⁻¹

theorem realProfile_pos (hT : 4 ≤ T) (s : ℝ) : 0 < realProfile T s := by
  have : 0 < T := by linarith
  unfold realProfile
  positivity

theorem root_below {s : ℝ} (hs : s ≤ T) (b : Bool) :
    root T b s = (Real.sqrt (T - s) : ℂ) := by
  have hroot : Complex.sqrt ((T : ℂ) - s) = Real.sqrt (T - s) := by
    rw [← Complex.ofReal_sub, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hs)),
      Complex.ofReal_re]
  cases b <;> simp [root, hroot]

theorem chart_below {s : ℝ} (hs : s ≤ T) (b : Bool) : chart T b s = realProfile T s := by
  rw [chart, root_below hs, realProfile, Complex.ofReal_inv, Complex.ofReal_add]

theorem im_chart_above (hT : 4 ≤ T) {s : ℝ} (hs : T ≤ s) :
    (chart T true s).im = Real.sqrt (s - T) / s := by
  have hn := Complex.zero_le_real.mpr (sub_nonneg.mpr hs)
  have he : Complex.sqrt ((T : ℂ) - s) = Complex.I * Real.sqrt (s - T) := by
    rw [show (T : ℂ) - s = -((s - T : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_neg_of_nonneg hn, Complex.sqrt_of_nonneg hn, Complex.ofReal_re]
  have hp : 0 ≤ T := by linarith
  simp [chart, root, he, Complex.inv_im, Complex.normSq_apply, Real.mul_self_sqrt hp,
    Real.mul_self_sqrt (sub_nonneg.mpr hs), show T + (s - T) = s by ring]

theorem trace_product (hT : 4 ≤ T) {s t : ℝ} (ht : t ∈ Icc (4 - s) 0) :
    upperTrace (channelProductBanks (chart T)) s t =
      chart T true s * realProfile T t + (realProfile T t : ℂ) * realProfile T (4 - s - t) +
      (realProfile T (4 - s - t) : ℂ) * chart T true s := by
  have ht' : t ≤ T := by linarith [ht.2]
  have hu' : 4 - s - t ≤ T := by linarith [ht.1]
  simp only [upperTrace, channelProductBanks, coordinate,
    show (4 : ℂ) - s - t = ((4 - s - t : ℝ) : ℂ) by push_cast; rfl,
    chart_below ht', chart_below hu']

theorem positive_below (hT : 4 ≤ T) {s t : ℝ} (hs : s ≤ T) (ht : t ∈ Icc (4 - s) 0) :
    0 < (upperTrace (channelProductBanks (chart T)) s t).re ∧
    (upperTrace (channelProductBanks (chart T)) s t).im = 0 := by
  have hs' := realProfile_pos hT s
  have ht' := realProfile_pos hT t
  have hu' := realProfile_pos hT (4 - s - t)
  rw [trace_product hT ht, chart_below hs]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, and_true]
  positivity

theorem positive_threshold (hT : 4 ≤ T) :
    0 < (upperTrace (channelProductBanks (chart T)) 4 0).re :=
  (positive_below hT hT (show (0 : ℝ) ∈ Icc (4 - 4) 0 by simp)).1

theorem absorption (hT : 4 ≤ T) {s t : ℝ} (hs : T ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    (upperTrace (channelProductBanks (chart T)) s t).im =
      Real.sqrt (s - T) / s * (realProfile T t + realProfile T (4 - s - t)) := by
  rw [trace_product hT ht]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    im_chart_above hT hs, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- The signed jump uses the delayed threshold T, even on the unshifted Atlas cut. -/
theorem chart_jump (hT : 4 ≤ T) (s : ℝ) :
    chart T true s - chart T false s = (2 * Complex.I) * ((Real.sqrt (s - T) / s : ℝ) : ℂ) := by
  rcases le_total s T with hs | hs
  · simp [chart_below hs, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hs)]
  have he : star (chart T true s) = chart T false s := by
    simp [chart, root]
  rw [← he, ← im_chart_above hT hs]
  apply Complex.ext <;> simp; ring

/-- The double jump of G comes only from its first summand. -/
theorem product_jump (hT : 4 ≤ T) (s t : ℝ) (c : Bool) :
    stJump (channelProductBanks (chart T)) c (s, t) =
      (2 * Complex.I) ^ 2 * ((Real.sqrt (s - T) / s * (Real.sqrt (t - T) / t) : ℝ) : ℂ) := by
  rw [show stJump (channelProductBanks (chart T)) c (s, t) =
      (chart T true s - chart T false s) * (chart T true t - chart T false t) by
        simp only [stJump, tJump, bankSigns, channelProductBanks]; ring,
    chart_jump hT, chart_jump hT, Complex.ofReal_mul]
  ring

/-- Hence the mixed discontinuity vanishes if either energy lies below the delayed support. -/
theorem product_gap (hT : 4 ≤ T) {s t : ℝ} (hs : s ≤ T ∨ t ≤ T) (c : Bool) :
    stJump (channelProductBanks (chart T)) c (s, t) = 0 := by
  rw [product_jump hT]
  rcases hs with hs | hs <;> simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hs)]

/-! ## The small root for the heavy cut [V,U] -/

variable {U V : ℝ}

def smallRoot (U V : ℝ) (b : Bool) (z : ℂ) : ℂ :=
  (root U b z - root V b z) / (root U b z + root V b z)

theorem root_product (U V : ℝ) (b : Bool) (z : ℂ) :
    (root U b z + root V b z) * (root U b z - root V b z) = (U : ℂ) - V := by
  rw [← sq_sub_sq, root_sq, root_sq, sub_sub_sub_cancel_right]

theorem root_sum_ne_zero (h : 1 ≤ U - V) (b : Bool) (z : ℂ) :
    root U b z + root V b z ≠ 0 := by
  apply left_ne_zero_of_mul (b := root U b z - root V b z)
  rw [root_product, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le h).ne'

theorem root_sum_ge (h : 1 ≤ U - V) {b : Bool} {z : ℂ} (hz : OnSide b z) :
    1 ≤ ‖root U b z + root V b z‖ := by
  have hq := root_diff_le_sum U V hz hz
  have hp := congrArg norm (root_product U V b z)
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans h)] at hp
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [one_pow, sq]
  exact h.trans (hp.symm.le.trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))

theorem smallRoot_norm (h : 1 ≤ U - V) {b : Bool} {z : ℂ} (hz : OnSide b z) :
    ‖smallRoot U V b z‖ ≤ 1 := by
  rw [smallRoot, norm_div, div_le_iff₀ (norm_pos_iff.mpr (root_sum_ne_zero h b z)), one_mul]
  exact root_diff_le_sum U V hz hz

theorem smallRoot_holder (h : 1 ≤ U - V) {b : Bool} {z w : ℂ}
    (hz : OnSide b z) (hw : OnSide b w) :
    dist (smallRoot U V b z) (smallRoot U V b w) ≤ 4 * dist z w ^ ((1 : ℝ) / 2) := by
  let D := fun z ↦ root U b z + root V b z
  let N := fun z ↦ root U b z - root V b z
  have he (x : ℂ) : D x * smallRoot U V b x = N x :=
    mul_div_cancel₀ _ (root_sum_ne_zero h b x)
  have hdiff : D z * (smallRoot U V b z - smallRoot U V b w) =
      N z - N w - (D z - D w) * smallRoot U V b w := by
    rw [mul_sub, he z, sub_mul, he w]
    ring
  have hD : 1 ≤ ‖D z‖ := root_sum_ge h hz
  have hN : dist (N z) (N w) ≤ 2 * dist z w ^ ((1 : ℝ) / 2) := by
    rw [two_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (root_holder U hz hw) (root_holder V hz hw))
  have hD' : dist (D z) (D w) ≤ 2 * dist z w ^ ((1 : ℝ) / 2) := by
    rw [two_mul]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add (root_holder U hz hw) (root_holder V hz hw))
  rw [dist_eq_norm]
  refine (le_mul_of_one_le_left (norm_nonneg _) hD).trans ?_
  rw [← norm_mul, hdiff]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, ← dist_eq_norm, ← dist_eq_norm]
  refine (add_le_add hN ((mul_le_of_le_one_right dist_nonneg (smallRoot_norm h hw)).trans hD')).trans_eq ?_
  ring

theorem smallRoot_block (h : 1 ≤ U - V) (hV : 4 ≤ V) :
    SlitBlock 0 (smallRoot U V false) (smallRoot U V) := by
  have hU : 4 ≤ U := by linarith
  have hroot {T : ℝ} (hT : 4 ≤ T) :
      DifferentiableOn ℂ (root T false) {z | ¬ OnCut z} :=
    Complex.differentiableOn_sqrt.comp
      (show DifferentiableOn ℂ (fun z : ℂ ↦ T - z) {z | ¬ OnCut z} by fun_prop)
      (fun _ hz ↦ slit hT hz)
  have he (b : Bool) (z : ℂ) (hz : ¬ OnCut z) :
      smallRoot U V b z = smallRoot U V false z := by
    cases b
    · rfl
    · simp only [smallRoot, root, Bool.false_eq_true, ite_false, ite_true,
        sqrt_star hU hz, sqrt_star hV hz, star_star]
  refine ⟨((hroot hU).sub (hroot hV)).div ((hroot hU).add (hroot hV))
    (fun z _ ↦ root_sum_ne_zero h false z), ?_, ⟨1, zero_le_one, ?_⟩,
    he, 1 / 2, by norm_num, ?_⟩
  · intro z hz
    simp only [smallRoot, root, Bool.false_eq_true, ite_false, sqrt_star hU hz,
      sqrt_star hV hz, star_div₀, star_sub, star_add]
  · intro z hz
    rw [← he (chartSign false z) z hz, Real.rpow_zero, one_mul]
    exact smallRoot_norm h (onSide_chartSign false z)
  · exact fun b ↦ CompactHolder.of_bound (by norm_num : (0 : ℝ) ≤ 4)
      (fun _ hz _ hw ↦ smallRoot_holder h hz hw)

end Froissart.Background
