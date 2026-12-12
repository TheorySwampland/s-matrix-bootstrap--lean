module

public import Froissart.SeedL1Real
public import Froissart.SeedEllipseCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct optical waves from a physical transfer estimate

All assumptions below are on the single real segment [4 − s, 0].
The reflected pair is computed using the exact Atlas normalization.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedL1

open Set MeasureTheory
open scoped Real
open SeedEllipse (wave wave_bankSlice)
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- The flat and inverse-cubic-in-√y estimates overlap up to y = 1.
The log-dependent splitting point is internal to the integral proof. -/
structure Bounds (f : ℂ → ℂ) (s C : ℝ) : Prop where
  nonneg : 0 ≤ C
  continuous : ContinuousOn (fun t : ℝ => f t) (Icc (4 - s) 0)
  small : ∀ y ∈ Icc (0 : ℝ) 1, ‖f (-(y : ℂ))‖ ≤ C * s * Real.log s ^ 2
  middle : ∀ y ∈ Ioc (0 : ℝ) 1, ‖f (-(y : ℂ))‖ ≤ C * s / (Real.log s * (√y) ^ 3)
  large : ∀ y ∈ Icc (1 : ℝ) (s - 4), ‖f (-(y : ℂ))‖ ≤ C * s / y ^ 2

variable {s C : ℝ} {f : ℂ → ℂ} {n : ℕ}

/-- Interface for pointwise estimates stated in the original physical coordinate. -/
theorem Bounds.of_physical (hs : 19 ≤ s) (hC : 0 ≤ C)
    (hc : ContinuousOn (fun t : ℝ => f t) (Icc (4 - s) 0))
    (h₀ : ∀ t ∈ Icc (4 - s) 0, ‖f t‖ ≤ C * s * Real.log s ^ 2)
    (h₁ : ∀ t ∈ Icc (4 - s) 0, -t ∈ Ioc (0 : ℝ) 1 →
      ‖f t‖ ≤ C * s / (Real.log s * (√(-t)) ^ 3))
    (h₂ : ∀ t ∈ Icc (4 - s) 0, 1 ≤ -t → ‖f t‖ ≤ C * s / (-t) ^ 2) :
    Bounds f s C := by
  have hmem (y : ℝ) (hy : y ∈ Icc 0 1) : -y ∈ Icc (4 - s) 0 :=
    ⟨by linarith [hy.2], neg_nonpos.mpr hy.1⟩
  refine ⟨hC, hc, ?_, ?_, ?_⟩
  · intro y hy
    simpa only [Complex.ofReal_neg] using h₀ (-y) (hmem y hy)
  · intro y hy
    simpa only [Complex.ofReal_neg, neg_neg] using
      h₁ (-y) (hmem y (Ioc_subset_Icc_self hy)) (by rw [neg_neg]; exact hy)
  · intro y hy
    have ht : -y ∈ Icc (4 - s) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa only [Complex.ofReal_neg, neg_neg] using h₂ (-y) ht (by linarith [hy.1])

/-- The single forward envelope in the manuscript gives both near-zero estimates. -/
theorem Bounds.of_envelope (hs : 19 ≤ s) (hC : 0 ≤ C)
    (hc : ContinuousOn (fun t : ℝ => f t) (Icc (4 - s) 0))
    (hnear : ∀ y ∈ Icc (0 : ℝ) 1, ‖f (-(y : ℂ))‖ ≤
      C * s * Real.log s ^ 2 / (1 + √y * Real.log s) ^ 3)
    (hfar : ∀ y ∈ Icc (1 : ℝ) (s - 4), ‖f (-(y : ℂ))‖ ≤ C * s / y ^ 2) :
    Bounds f s C := by
  have hs₀ : 0 < s := by linarith
  have hL := Real.log_pos (by linarith : 1 < s)
  refine ⟨hC, hc, ?_, ?_, hfar⟩
  · intro y hy
    exact (hnear y hy).trans (div_le_self (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  intro y hy
  have hp := Real.sqrt_pos.mpr hy.1
  have hq := mul_pos hp hL
  refine (hnear y (Ioc_subset_Icc_self hy)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hq 3)
    (pow_le_pow_left₀ hq.le (le_add_of_nonneg_left zero_le_one) 3)).trans_eq ?_
  field_simp

/-- The physical mass has no logarithmic loss. -/
theorem Bounds.integral_le (h : Bounds f s C) (hs : 19 ≤ s) :
    (∫ t in (4 - s)..0, ‖f t‖) ≤ 4 * C * s := by
  have hs₀ : 0 < s := by linarith
  have hL : 1 ≤ Real.log s :=
    (Real.le_log_iff_exp_le hs₀).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hmap : MapsTo (fun y : ℝ => -y) (Icc 0 (s - 4)) (Icc (4 - s) 0) :=
    fun _ hy => ⟨by linarith [hy.2], neg_nonpos.mpr hy.1⟩
  have hc : ContinuousOn (fun y : ℝ => ‖f (-(y : ℂ))‖) (Icc 0 (s - 4)) := by
    simpa only [Function.comp_def, Complex.ofReal_neg] using
      h.continuous.norm.comp continuous_neg.continuousOn hmap
  have hi := integral_three (by linarith : 1 ≤ s - 4) hL (mul_nonneg h.nonneg hs₀.le)
    hc h.small h.middle h.large
  have he := intervalIntegral.integral_comp_neg (fun t : ℝ => ‖f t‖)
    (a := 0) (b := s - 4)
  simp only [Complex.ofReal_neg, neg_sub, neg_zero] at he
  rw [← he]
  exact hi.trans_eq (by ring)

/-- The rescaling identity is algebraic and applies to an arbitrary function. -/
theorem wave_transfer (f : ℂ → ℂ) (n : ℕ) (hs : 4 ≤ s) :
    wave f n s =
      (∫ t in (4 - s)..0, f t * (legendre n (1 + 2 * t / (s - 4)) : ℂ)) /
        (↑(2 * √(s * (s - 4))) : ℂ) :=
  wave_bankSlice (fun _ p => f p.2) n hs

/-- The spin-uniform estimate for any continuous physical trace. -/
theorem norm_wave_le_integral (hs : 8 ≤ s)
    (hc : ContinuousOn (fun t : ℝ => f t) (Icc (4 - s) 0)) (n : ℕ) :
    ‖wave f n s‖ ≤ (∫ t in (4 - s)..0, ‖f t‖) / s := by
  have hs₄ : 4 < s := by linarith
  have hs₀ : 0 < s := by linarith
  have hd : s ≤ 2 * √(s * (s - 4)) := by
    have he := Real.sq_sqrt (mul_nonneg hs₀.le (sub_nonneg.mpr hs₄.le))
    nlinarith [Real.sqrt_nonneg (s * (s - 4)), mul_nonneg hs₀.le (sub_nonneg.mpr hs)]
  have hi : ‖∫ t in (4 - s)..0, f t * (legendre n (1 + 2 * t / (s - 4)) : ℂ)‖ ≤
      ∫ t in (4 - s)..0, ‖f t‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (sub_nonpos.mpr hs₄.le)
      (Filter.Eventually.of_forall fun t ht => ?_)
      (hc.norm.intervalIntegrable_of_Icc (sub_nonpos.mpr hs₄.le))
    have hz : 1 + 2 * t / (s - 4) ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · have hlow : -2 ≤ 2 * t / (s - 4) :=
          (le_div_iff₀ (sub_pos.mpr hs₄)).mpr (by linarith [ht.1])
        linarith only [hlow]
      · exact add_le_of_nonpos_right
          (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (sub_nonneg.mpr hs₄.le))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_le_one n hz)
  rw [wave_transfer f n hs₄.le, norm_div, Complex.norm_real, Real.norm_of_nonneg (hs₀.le.trans hd)]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hs₀ hd).trans
    (div_le_div_of_nonneg_right hi hs₀.le)

theorem Bounds.wave_le (h : Bounds f s C) (hs : 19 ≤ s) (n : ℕ) :
    ‖wave f n s‖ ≤ 4 * C := by
  have hs₀ : 0 < s := by linarith
  refine (norm_wave_le_integral (by linarith : 8 ≤ s) h.continuous n).trans ?_
  exact (div_le_iff₀ hs₀).mpr (h.integral_le hs)

/-- Complex-valued counterpart of Rate.symmetric_row. -/
theorem symmetric_row {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (hn : Even n) :
    (∫ z in (-1 : ℝ)..1, (g z + g (-z)) * (legendre n z : ℂ)) =
      2 * ∫ z in (-1 : ℝ)..1, g z * (legendre n z : ℂ) := by
  have hg' : ContinuousOn (fun z => g (-z)) (Icc (-1 : ℝ) 1) :=
    hg.comp continuous_neg.continuousOn fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hp := (Complex.continuous_ofReal.comp (continuous_legendre n)).continuousOn
    (s := Icc (-1 : ℝ) 1)
  have h₁ : IntervalIntegrable (fun z => g z * (legendre n z : ℂ)) volume (-1) 1 :=
    (hg.mul hp).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable (fun z => g (-z) * (legendre n z : ℂ)) volume (-1) 1 :=
    (hg'.mul hp).intervalIntegrable_of_Icc (by norm_num)
  have href := intervalIntegral.integral_comp_neg (fun z => g z * (legendre n z : ℂ))
    (a := -1) (b := 1)
  simp only [legendre_neg, hn.neg_one_pow, one_mul, neg_neg] at href
  simp only [add_mul]
  rw [intervalIntegral.integral_add h₁ h₂, href, two_mul]

/-- Symmetrization doubles every even partial wave, including spin zero. -/
theorem wave_pair (hs : 4 ≤ s)
    (hc : ContinuousOn (fun t : ℝ => f t) (Icc (4 - s) 0)) (hn : Even n) :
    wave (fun z => f z + f (4 - (s : ℂ) - z)) n s = 2 * wave f n s := by
  let g (z : ℝ) := f (transferOfCos s z)
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) := by
    unfold g
    simp only [transferOfCos_real]
    refine hc.comp (f := fun z : ℝ => (s - 4) / 2 * (z - 1)) (by fun_prop) ?_
    intro z hz
    have h := sub_nonneg.mpr hs
    exact ⟨by linarith only [mul_nonneg h (sub_nonneg.mpr hz.1)],
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg h (by norm_num)) (sub_nonpos.mpr hz.2)⟩
  have he := symmetric_row hg hn
  simp only [g, Complex.ofReal_neg, transferOfCos_neg] at he
  unfold wave
  rw [he]
  ring

theorem Bounds.wave_pair_le (h : Bounds f s C) (hs : 19 ≤ s) (hn : Even n) :
    ‖wave (fun z => f z + f (4 - (s : ℂ) - z)) n s‖ ≤ 8 * C := by
  rw [wave_pair (by linarith : 4 ≤ s) h.continuous hn, norm_mul, Complex.norm_ofNat]
  linarith only [h.wave_le hs n]

/-- The direct sector needs to be verified for a single orientation only. -/
theorem Bounds.wave_pair_sector (h : Bounds f s C) (hs : 19 ≤ s) (hn : Even n)
    {D : ℝ} (hpos : 0 ≤ (wave f n s).im) (hsec : |(wave f n s).re| ≤ D * (wave f n s).im) :
    let d := wave (fun z => f z + f (4 - (s : ℂ) - z)) n s
    0 ≤ d.im ∧ d.im ≤ 8 * C ∧ |d.re| ≤ D * d.im := by
  dsimp only
  refine ⟨?_, (Complex.im_le_norm _).trans (h.wave_pair_le hs hn), ?_⟩
  · rw [wave_pair (by linarith : 4 ≤ s) h.continuous hn, two_mul, Complex.add_im]
    exact add_nonneg hpos hpos
  · rw [wave_pair (by linarith : 4 ≤ s) h.continuous hn, two_mul, Complex.add_re, Complex.add_im,
      mul_add]
    exact (abs_add_le _ _).trans (add_le_add hsec hsec)

end Froissart.SeedL1
