module

public import Froissart.BackgroundWave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One quantitative background comparison for the optical seed

The positive transfer strip handles even degrees at least two. At degree zero
we restrict the physical absorption integral to [-1,0]. Both arguments keep
the factor s⁻² and are uniform for s ≥ 35/2. A bounded-energy ellipse and a
decaying crossed wave can then use the same comparison constant.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory Filter
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Background

variable {s t : ℝ}

private theorem roots (hs : 35 / 2 ≤ s) :
    0 < √(s * (s-4)) ∧ √(s * (s-4)) ≤ s ∧ 1/2 ≤ √(s-17) := by
  have hs₀ : 0 < s := by linarith
  have hs₄ : 0 < s-4 := by linarith
  exact ⟨by positivity, sqrt_le_iff.mpr ⟨hs₀.le,by nlinarith⟩,
    le_sqrt_of_sq_le (by linarith)⟩

/-- The rightmost unit transfer interval is entirely physical for s ≥ 35/2. -/
theorem realProfile_tenth (ht : -1 ≤ t) : 1/10 ≤ realProfile 17 t := by
  have h₁ : √(17 : ℝ) ≤ 5 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₂ : √(17-t) ≤ 5 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [realProfile,one_div]
  exact inv_anti₀ (by positivity) (by linarith)

theorem sWave_uniform (hs : 35 / 2 ≤ s) :
    (1/40) / s^2 ≤ (partialWave productTrace 0 s).im := by
  obtain ⟨hroot,hle,hhalf⟩ := roots hs
  have hs₀ : 0 < s := by linarith
  have hT : (4 : ℝ) ≤ 17 := by norm_num
  have hsT : 17 ≤ s := by linarith
  have hc : Continuous (upperTrace productTrace s) :=
    continuous_upperTrace (product_block hT).boundary (hT.trans hsT)
  let f := fun t : ℝ => (upperTrace productTrace s t).im
  have hf : Continuous f := Complex.continuous_im.comp hc
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc (4-s) 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change 0 ≤ (upperTrace productTrace s t).im
    rw [absorption hT hsT (Ioc_subset_Icc_self ht)]
    exact mul_nonneg (by positivity) (add_nonneg (realProfile_pos hT _).le
      (realProfile_pos hT _).le)
  have hsub : Icc (-1 : ℝ) 0 ⊆ Icc (4-s) 0 := Icc_subset_Icc (by linarith) le_rfl
  have hstrip : (∫ _ in (-1 : ℝ)..0, (1/2)/s * (1/10)) ≤ ∫ t in (-1 : ℝ)..0, f t := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hf.intervalIntegrable _ _) ?_
    intro t ht
    change (1/2)/s * (1/10) ≤ (upperTrace productTrace s t).im
    rw [absorption hT hsT (hsub ht)]
    exact mul_le_mul (div_le_div_of_nonneg_right hhalf hs₀.le)
      ((realProfile_tenth ht.1).trans (le_add_of_nonneg_right (realProfile_pos hT _).le))
      (by norm_num) (by positivity)
  have hfull := hstrip.trans (intervalIntegral.integral_mono_interval
    (by linarith) (by norm_num) le_rfl hnon (hf.intervalIntegrable _ _))
  have he : (∫ t in (4-s)..0, f t) = (∫ t in (4-s)..0, upperTrace productTrace s t).im :=
    intervalIntegral.intervalIntegral_im (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,zero_add,one_mul,he] at hfull
  simp only [partialWave,legendre_zero,Complex.ofReal_one,mul_one,Complex.div_ofReal_im]
  calc
    _ = ((1/2)/s * (1/10)) / (2*s) := by field_simp <;> ring
    _ ≤ ((1/2)/s * (1/10)) / (2*√(s*(s-4))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hle (by norm_num))
    _ ≤ _ := div_le_div_of_nonneg_right hfull (by positivity)

/-- Uniform remnant of the strip [17.01,17.02] in the positive projection. -/
def stripConstant : ℝ :=
  2 / π * (arcosh (1001 / 1000) * exp (-Rate.α (35/2) (171/10)) *
    ((1/2) * (√(1/100) / 18)) * (1702/100 - 1701/100))

theorem stripConstant_pos : 0 < stripConstant := by
  have hc := arcosh_pos (by norm_num : (1 : ℝ) < 1001/1000)
  have hd : (0 : ℝ) < 1702/100 - 1701/100 := by norm_num
  unfold stripConstant
  positivity

theorem higherReserve_uniform (hs : 35 / 2 ≤ s) : stripConstant / s^2 ≤ higherReserve s := by
  obtain ⟨hroot,hle,hhalf⟩ := roots hs
  have hs₀ : 0 < s := by linarith
  have hs₄ : 4 < s := by linarith
  have hd := sub_pos.mpr hs₄
  have hp : 2 / (π*s) ≤ projectionFactor s := by
    unfold projectionFactor
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hle pi_pos.le)
  have he : exp (-Rate.α (35/2) (171/10)) ≤ exp (-Rate.α s (171/10)) := by
    rw [exp_le_exp,neg_le_neg_iff,Rate.α,Rate.α,
      Real.arcosh_le_arcosh (by positivity) (by norm_num)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (by linarith))
  have hc := arcosh_pos (by norm_num : (1 : ℝ) < 1001/1000)
  have hl : (0 : ℝ) < 1702/100 - 1701/100 := by norm_num
  have h₁ := mul_le_mul_of_nonneg_left he hc.le
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hhalf hs₀.le)
    (by positivity : (0 : ℝ) ≤ √(1/100) / 18)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hl.le
  unfold higherReserve
  refine le_trans (le_of_eq ?_) (mul_le_mul hp h₃ (by positivity) (projectionFactor_pos hs₄).le)
  unfold stripConstant
  field_simp
  <;> ring

/-- One spin-independent and energy-independent constant for the very same
positive product background used in the seed. -/
theorem uniform_reserve :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 35/2 ≤ s → ∀ n : ℕ, Even n →
      c / s^2 * exp (-(n : ℝ) * Rate.α s (171/10)) ≤ (partialWave productTrace n s).im := by
  refine ⟨min (1/40) stripConstant,lt_min (by norm_num) stripConstant_pos,?_⟩
  intro s hs n hn
  have h : min (1/40) stripConstant / s^2 ≤ reserve s := by
    unfold reserve
    exact le_min
      ((div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (sWave_uniform hs))
      ((div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (higherReserve_uniform hs))
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans (reserve_lower (by linarith : 17 < s) hn)

variable {Y M C L R : ℝ} {B : Trace}

/-- Below the onset the optical wave is real. Up to Y its full norm obeys
a compact ellipse bound. Beyond Y only the crossed remainder has to be
compared to the background, as the direct pair has its own sector. -/
theorem Comparison.of_exponential (hY : 35/2 ≤ Y) (hM : 0 ≤ M)
    (hr : ∀ s ∈ Ioc (4 : ℝ) 17, ∀ n : ℕ, Even n → (partialWave B n s).im = 0)
    (he : ∀ s ∈ Ioc (17 : ℝ) (35/2), ∀ n : ℕ, Even n → (partialWave B n s).im = 0)
    (hl : ∀ s ∈ Icc (35/2 : ℝ) Y, ∀ n : ℕ, Even n →
      ‖partialWave B n s‖ ≤ L * exp (-(n : ℝ) * Rate.α s (171/10)))
    (hh : ∀ s : ℝ, Y < s → ∀ n : ℕ, Even n → ∃ d w : ℂ,
      partialWave B n s = d + w ∧ 0 ≤ d.im ∧ d.im ≤ M ∧ |d.re| ≤ C * d.im ∧
      ‖w‖ ≤ R / s^2 * exp (-(n : ℝ) * Rate.α s (171/10))) :
    ∃ K D E : ℝ, Comparison B K D E := by
  obtain ⟨c,hc,hfloor⟩ := uniform_reserve
  let H := max (|L| * Y^2) |R|
  let K := H / c
  have hH : 0 ≤ H := (abs_nonneg R).trans (le_max_right _ _)
  have hK : 0 ≤ K := div_nonneg hH hc.le
  have hmul : K * c = H := div_mul_cancel₀ _ hc.ne'
  have hdom (s : ℝ) (hs : 35/2 ≤ s) (n : ℕ) (hn : Even n) :
      H / s^2 * exp (-(n : ℝ) * Rate.α s (171/10)) ≤
        K * (partialWave productTrace n s).im := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hfloor s hs n hn) hK)
    rw [← hmul,mul_div_assoc,mul_assoc]
  have hcompact (s : ℝ) (hs : s ∈ Icc (35/2 : ℝ) Y) (n : ℕ) (hn : Even n) :
      -K * (partialWave productTrace n s).im ≤ (partialWave B n s).im ∧
      ‖partialWave B n s‖^2 ≤ 2*K^2 * (partialWave productTrace n s).im := by
    have hs₀ : 0 < s := by linarith [hs.1]
    have hL : L ≤ H / s^2 := by
      apply (le_div_iff₀ (pow_pos hs₀ 2)).mpr
      exact (mul_le_mul (le_abs_self L) (pow_le_pow_left₀ hs₀.le hs.2 2)
        (sq_nonneg _) (abs_nonneg _)).trans (le_max_left _ _)
    have hw := (hl s hs n hn).trans
      ((mul_le_mul_of_nonneg_right hL (exp_pos _).le).trans (hdom s hs.1 n hn))
    have hg : 0 ≤ (partialWave productTrace n s).im := (wave_pos (by linarith [hs.1] : 17 < s) hn).le
    have hg' : (partialWave productTrace n s).im ≤ 1 :=
      (Complex.im_le_norm _).trans (wave_norm_le_one (by linarith [hs.1] : 4 ≤ s) n)
    simpa using split_sector (d := 0) (w := partialWave B n s) (g := partialWave productTrace n s)
      (M := 0) (C := 0) (K := K) le_rfl (by simp) (by simp) (by simp) hw hg hg'
  refine ⟨K,_,_,Comparison.of_split (C := C) (E := 2*K^2) hY hK hM hr ?_ ?_ ?_⟩
  · intro s hs n hn
    rcases le_or_gt s (35/2) with h|h
    · rw [he s ⟨hs.1,h⟩ n hn]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (wave_pos hs.1 hn).le
    exact (hcompact s ⟨h.le,hs.2⟩ n hn).1
  · intro s hs n hn
    exact (hcompact s ⟨hs.1.le,hs.2⟩ n hn).2
  intro s hs n hn
  obtain ⟨d,w,hb,hd,hm,hc',hw⟩ := hh s hs n hn
  have hR : R ≤ H := (le_abs_self R).trans (le_max_right _ _)
  exact ⟨d,w,hb,hd,hm,hc',hw.trans
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR (sq_nonneg s))
      (exp_pos _).le).trans (hdom s (hY.trans hs.le) n hn))⟩

end Froissart.Background
