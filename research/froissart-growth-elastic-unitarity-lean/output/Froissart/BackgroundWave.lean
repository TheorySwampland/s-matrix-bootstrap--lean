module

public import Froissart.BoundarySeed
public import Froissart.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive background at every even spin

For the product background with delayed threshold 17 the imaginary part of
the transfer absorption factors into two nonnegative one-variable functions.
Restricting the positive inversion integral to [17.01,17.02] pays the cost of
enlarging the pole to 17.1. This leaves a continuous positive coefficient
independent of the spin. The degree-zero term comes from the original physical
integral, since two subtractions preclude using inversion at that degree.

The product also admits uniform norm and sector estimates. For a given second
summand satisfying explicit comparisons, the same combined amplitude inherits
the compact floor, the global seed estimate and the optical coefficient.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {s t : ℝ} {n : ℕ}

/-- A nonnegative imaginary transfer absorption with a floor on one strip
gives a quantitative lower bound for every even degree at least two.
The Lebesgue length of the strip is evaluated inside the actual spectrum. -/
theorem Amplitude.lower_of_transfer_strip {p l r b c m : ℝ}
    {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : Amplitude p A B) (hp : 0 ≤ p) (hp' : p < 2)
    (hs : 4 < s) (hn : Even n) (hn' : 2 ≤ n)
    (hl : 4 < l) (hr : l ≤ r) (hc : 1 < c) (hb : c ^ 2 * r ≤ b)
    (hm : 0 ≤ m) (hnn : ∀ t : ℝ, 4 < t → 0 ≤ (transferJump B s t).im)
    (hstrip : ∀ t ∈ Icc l r, m ≤ (transferJump B s t).im) :
    projectionFactor s *
        (arcosh c * exp (-((n : ℝ) + 1) * Rate.α s b) * m * (r - l)) ≤
      (partialWave B n s).im := by
  obtain ⟨hi, he⟩ := jump_im h.toAnalyticBlock hp hp' hs hn'
    (h.inversion hp hp' hs hn hn')
  have hpos : 0 ≤ᵐ[spectrum] (fun t ↦ weightQ s n t * (transferJump B s t).im) := by
    filter_upwards [ae_spectrum] with t ht
    exact mul_nonneg (weightQ_pos hs (by linarith : 0 < t) n).le (hnn t ht)
  have hlo (t : ℝ) (ht : t ∈ Icc l r) :
      arcosh c * exp (-((n : ℝ) + 1) * Rate.α s b) * m ≤
        weightQ s n t * (transferJump B s t).im := by
    have ht₀ : 0 < t := by linarith [ht.1]
    have hq : arcosh c * exp (-((n : ℝ) + 1) * Rate.α s b) ≤ weightQ s n t :=
      scaled_qLeg_lower (b' := b) (sub_pos.mpr hs) ht₀ hc
        ((mul_le_mul_of_nonneg_left ht.2 (sq_nonneg c)).trans hb) n
    exact mul_le_mul hq (hstrip t ht) hm (weightQ_pos hs ht₀ n).le
  have hj : Icc l r ⊆ Ioi (4 : ℝ) := fun _ ht ↦ hl.trans_le ht.1
  have hv : spectrum (Icc l r) = volume (Icc l r) := by
    rw [spectrum, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hj]
  have hfin : spectrum (Icc l r) ≠ ⊤ := by
    rw [hv]
    exact measure_Icc_lt_top.ne
  have hlen : spectrum.real (Icc l r) = r - l := by
    rw [measureReal_def, hv]
    exact Real.volume_real_Icc_of_le hr
  have hlow := (setIntegral_ge_of_const_le_real measurableSet_Icc hfin hlo hi.integrableOn).trans
    (setIntegral_le_integral hi hpos)
  rw [hlen] at hlow
  rw [← he]
  exact mul_le_mul_of_nonneg_left hlow (projectionFactor_pos hs).le

namespace Background

variable {T : ℝ}

theorem product_amplitude (hT : 4 ≤ T) :
    Amplitude 0 (channelProduct (profile T)) (channelProductBanks (chart T)) :=
  ⟨product_block hT, fun p _ ↦ channelProduct_crossing _ p⟩

/-- The t jump on the upper s bank. The complementary coordinate is below
the delayed threshold. After division by 2i the t factor is real. -/
theorem product_transfer (hT : 4 ≤ T) (hs : 4 ≤ s) (ht : 4 < t) :
    transferJump (channelProductBanks (chart T)) s t =
      (chart T true s + (realProfile T (4 - s - t) : ℂ)) *
        ((√(t - T) / t : ℝ) : ℂ) := by
  have hu : 4 - s - t ≤ T := by linarith
  have he : tJump (channelProductBanks (chart T)) true false (s, t) =
      (chart T true s + chart T false ((4 - s - t : ℝ) : ℂ)) *
        (chart T true t - chart T false t) := by
    simp only [tJump, bankSigns, channelProductBanks, coordinate,
      show (4 : ℂ) - s - t = ((4 - s - t : ℝ) : ℂ) by push_cast; rfl]
    ring
  have h₂ : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [transferJump, he, chart_below hu, chart_jump hT, ← mul_assoc,
    mul_right_comm _ (2 * Complex.I), mul_div_cancel_right₀ _ h₂]

/-- Exact nonnegative density, also on the part of the Atlas cut below T. -/
theorem product_transfer_im (hT : 4 ≤ T) (hs : T ≤ s) (ht : 4 < t) :
    (transferJump (channelProductBanks (chart T)) s t).im =
      √(s - T) / s * (√(t - T) / t) := by
  rw [product_transfer hT (hT.trans hs) ht, Complex.mul_im, Complex.add_im,
    Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, add_zero,
    im_chart_above hT hs]

/-- Strict positivity of the S wave follows from positive physical absorption
on a nondegenerate interval. -/
theorem product_sWave_pos (hT : 4 ≤ T) (hs : T < s) :
    0 < (partialWave (channelProductBanks (chart T)) 0 s).im := by
  have hs₄ := hT.trans_lt hs
  have hs₀ : 0 < s := by linarith
  have hf := continuous_upperTrace (product_block hT).boundary hs₄.le
  have hpos (t : ℝ) (ht : t ∈ Icc (4 - s) 0) :
      0 < (upperTrace (channelProductBanks (chart T)) s t).im := by
    rw [absorption hT hs.le ht]
    exact mul_pos (div_pos (sqrt_pos.mpr (sub_pos.mpr hs)) hs₀)
      (add_pos (realProfile_pos hT _) (realProfile_pos hT _))
  have hlt : 4 - s < 0 := sub_neg.mpr hs₄
  have hmem : (0 : ℝ) ∈ Icc (4 - s) 0 := ⟨hlt.le, le_rfl⟩
  have hi : 0 < ∫ t in (4 - s)..0, (upperTrace (channelProductBanks (chart T)) s t).im :=
    intervalIntegral.integral_pos hlt (Complex.continuous_im.comp hf).continuousOn
      (fun t ht ↦ (hpos t (Ioc_subset_Icc_self ht)).le) ⟨0, hmem, hpos 0 hmem⟩
  have him : (∫ t in (4 - s)..0, (upperTrace (channelProductBanks (chart T)) s t).im) =
      (∫ t in (4 - s)..0, upperTrace (channelProductBanks (chart T)) s t).im :=
    intervalIntegral.intervalIntegral_im (hf.intervalIntegrable _ _)
  rw [him] at hi
  simp only [partialWave, legendre_zero, Complex.ofReal_one, mul_one, Complex.div_ofReal_im]
  exact div_pos hi (mul_pos (by norm_num) (sqrt_pos.mpr (mul_pos hs₀ (sub_pos.mpr hs₄))))

/-- Effective coefficient of the exponential lower bound for n ≥ 2.
Only one fixed strip of length 1/100 contributes. -/
def higherReserve (s : ℝ) : ℝ :=
  projectionFactor s * (arcosh (1001 / 1000) * exp (-Rate.α s (171 / 10)) *
    (√(s - 17) / s * (√(1 / 100) / 18)) * (1702 / 100 - 1701 / 100))

theorem higherReserve_pos (hs : 17 < s) : 0 < higherReserve s := by
  have hp := projectionFactor_pos (show 4 < s by linarith)
  have hc := arcosh_pos (by norm_num : (1 : ℝ) < 1001 / 1000)
  have hd : (0 : ℝ) < 1702 / 100 - 1701 / 100 := by norm_num
  have hs₀ : 0 < s := by linarith
  have ht := sub_pos.mpr hs
  unfold higherReserve
  positivity

theorem higherWave_lower (hs : 17 < s) (hn : Even n) (hn' : 2 ≤ n) :
    higherReserve s * exp (-(n : ℝ) * Rate.α s (171 / 10)) ≤
      (partialWave (channelProductBanks (chart 17)) n s).im := by
  have hT : (4 : ℝ) ≤ 17 := by norm_num
  have hs₀ : 0 < s := by linarith
  have hs₄ : 4 < s := by linarith
  have hnn (t : ℝ) (ht : 4 < t) :
      0 ≤ (transferJump (channelProductBanks (chart 17)) s t).im := by
    rw [product_transfer_im hT hs.le ht]
    have ht₀ : 0 < t := by linarith
    positivity
  have hstrip (t : ℝ) (ht : t ∈ Icc (1701 / 100 : ℝ) (1702 / 100)) :
      √(s - 17) / s * (√(1 / 100) / 18) ≤
        (transferJump (channelProductBanks (chart 17)) s t).im := by
    have ht₀ : 0 < t := by linarith [ht.1]
    rw [product_transfer_im hT hs.le (by linarith [ht.1])]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (by linarith [ht.1]))
      ht₀ (by linarith [ht.2])
  have hlow := (product_amplitude hT).lower_of_transfer_strip le_rfl (by norm_num)
    hs₄ hn hn' (by norm_num : (4 : ℝ) < 1701 / 100)
    (by norm_num : (1701 / 100 : ℝ) ≤ 1702 / 100)
    (by norm_num : (1 : ℝ) < 1001 / 1000)
    (by norm_num : (1001 / 1000 : ℝ) ^ 2 * (1702 / 100) ≤ 171 / 10)
    (by positivity : 0 ≤ √(s - 17) / s * (√(1 / 100) / 18)) hnn hstrip
  refine le_trans (le_of_eq ?_) hlow
  rw [higherReserve, show -((n : ℝ) + 1) * Rate.α s (171 / 10) =
      -Rate.α s (171 / 10) + -(n : ℝ) * Rate.α s (171 / 10) by ring, exp_add]
  ring

/-- Take the smaller of the actual S wave and the higher-spin coefficient.
The same function works for every compact interval above the delay. -/
def reserve (s : ℝ) : ℝ :=
  min (partialWave (channelProductBanks (chart 17)) 0 s).im (higherReserve s)

theorem reserve_pos (hs : 17 < s) : 0 < reserve s :=
  lt_min (product_sWave_pos (by norm_num) hs) (higherReserve_pos hs)

theorem reserve_lower (hs : 17 < s) (hn : Even n) :
    reserve s * exp (-(n : ℝ) * Rate.α s (171 / 10)) ≤
      (partialWave (channelProductBanks (chart 17)) n s).im := by
  by_cases hn₀ : n = 0
  · subst n
    rw [Nat.cast_zero, neg_zero, zero_mul, exp_zero, mul_one]
    exact min_le_left _ _
  have hn₂ : 2 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hm : reserve s ≤ higherReserve s := min_le_right _ _
  exact (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans (higherWave_lower hs hn hn₂)

theorem wave_pos (hs : 17 < s) (hn : Even n) :
    0 < (partialWave (channelProductBanks (chart 17)) n s).im :=
  (mul_pos (reserve_pos hs) (exp_pos _)).trans_le (reserve_lower hs hn)

theorem continuousOn_higherReserve : ContinuousOn higherReserve (Ioi 17) := by
  have hs (s : ℝ) (h : s ∈ Ioi (17 : ℝ)) : 0 < s := by linarith [mem_Ioi.mp h]
  have hd (s : ℝ) (h : s ∈ Ioi (17 : ℝ)) : 0 < s - 4 := by linarith [mem_Ioi.mp h]
  have hp : ContinuousOn projectionFactor (Ioi 17) := by
    unfold projectionFactor
    exact continuousOn_const.div
      (show Continuous (fun s : ℝ ↦ π * √(s * (s - 4))) by fun_prop).continuousOn
      (fun s h ↦ (mul_pos pi_pos (sqrt_pos.mpr (mul_pos (hs s h) (hd s h)))).ne')
  have ha : ContinuousOn (fun s ↦ Rate.α s (171 / 10)) (Ioi 17) := by
    have h₁ : ContinuousOn (fun s : ℝ ↦ 1 + 2 * (171 / 10) / (s - 4)) (Ioi 17) :=
      continuousOn_const.add (continuousOn_const.div
        ((continuousOn_id' _).sub continuousOn_const) (fun x hx ↦ (hd x hx).ne'))
    exact Real.continuousOn_arcosh.comp' h₁ fun x hx ↦
      le_add_of_nonneg_right (div_nonneg (by norm_num) (hd x hx).le)
  have hq : ContinuousOn (fun s : ℝ ↦ √(s - 17) / s) (Ioi 17) :=
    (show Continuous (fun s : ℝ ↦ √(s - 17)) by fun_prop).continuousOn.div
      (continuousOn_id' _) (fun s h ↦ (hs s h).ne')
  unfold higherReserve
  exact hp.mul (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ha.neg)).mul
    (hq.mul continuousOn_const)).mul continuousOn_const)

theorem continuousOn_reserve : ContinuousOn reserve (Ioi 17) := by
  have h := (product_block (by norm_num : (4 : ℝ) ≤ 17)).boundary
  have hc : ContinuousOn (fun s ↦ (partialWave (channelProductBanks (chart 17)) 0 s).im)
      (Ioi 17) :=
    Complex.continuous_im.comp_continuousOn ((continuousOn_partialWave h 0).mono
      (fun s hs ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hs])))
  exact hc.inf continuousOn_higherReserve

theorem compact_seed {K : Set ℝ} (hK : IsCompact K) (hn : K.Nonempty) (hsub : K ⊆ Ioi 17) :
    ∃ q : ℝ, 0 < q ∧ ∀ s ∈ K, ∀ n : ℕ, Even n →
      q * exp (-(n : ℝ) * Rate.α s (171 / 10)) ≤
        (partialWave (channelProductBanks (chart 17)) n s).im := by
  obtain ⟨s₀, h₀, hmin⟩ := hK.exists_isMinOn hn (continuousOn_reserve.mono hsub)
  refine ⟨reserve s₀, reserve_pos (hsub h₀), fun s hs n he ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right (isMinOn_iff.mp hmin s hs) (exp_pos _).le).trans
    (reserve_lower (hsub hs) he)

/-- The closed early interval used to control the signed heavy correction. -/
theorem early_seed :
    ∃ q : ℝ, 0 < q ∧ ∀ s ∈ Icc (35 / 2 : ℝ) 22, ∀ n : ℕ, Even n →
      q * exp (-(n : ℝ) * Rate.α s (171 / 10)) ≤
        (partialWave (channelProductBanks (chart 17)) n s).im := by
  refine compact_seed isCompact_Icc (nonempty_Icc.mpr (by norm_num)) ?_
  exact fun _ hs ↦ mem_Ioi.mpr (by linarith [hs.1])

end Background

/-! ## Passing a linear sector through each projection -/

/-- A linear sector for the normalized transfer jump survives inversion.
No cancellation of an oscillating Legendre test is required. -/
theorem Amplitude.norm_le_transfer_sector {p C : ℝ}
    {A : Point → ℂ} {B : Trace} (h : Amplitude p A B)
    (hp : 0 ≤ p) (hp' : p < 2) (hs : 4 < s) (hn : Even n) (hn' : 2 ≤ n)
    (hsector : ∀ t : ℝ, 4 < t → ‖transferJump B s t‖ ≤ C * (transferJump B s t).im) :
    ‖partialWave B n s‖ ≤ C * (partialWave B n s).im := by
  have hinv := h.inversion hp hp' hs hn hn'
  obtain ⟨hi, he⟩ := jump_im h.toAnalyticBlock hp hp' hs hn' hinv
  have hb : ‖∫ t, (weightQ s n t : ℂ) * transferJump B s t ∂spectrum‖ ≤
      ∫ t, C * (weightQ s n t * (transferJump B s t).im) ∂spectrum := by
    refine norm_integral_le_of_norm_le (hi.const_mul C) ?_
    filter_upwards [ae_spectrum] with t ht
    have hq := weightQ_pos hs (by linarith : 0 < t) n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hsector t ht) hq.le
  rw [integral_const_mul] at hb
  have hf := projectionFactor_pos hs
  rw [← he, show partialWave B n s = _ from hinv, fg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hf.le, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hb hf.le

/-- At degree zero the physical integral itself is a positive linear operator. -/
theorem norm_sWave_le_physical_sector {C : ℝ} {A : Point → ℂ} {B : Trace}
    (h : HasBankValues A B) (hs : 4 < s)
    (hsector : ∀ t ∈ Icc (4 - s) 0, ‖upperTrace B s t‖ ≤ C * (upperTrace B s t).im) :
    ‖partialWave B 0 s‖ ≤ C * (partialWave B 0 s).im := by
  have hc := continuous_upperTrace h hs.le
  have hi : ‖∫ t in (4 - s)..0, upperTrace B s t‖ ≤
      ∫ t in (4 - s)..0, C * (upperTrace B s t).im :=
    intervalIntegral.norm_integral_le_of_norm_le (sub_nonpos.mpr hs.le)
      (Eventually.of_forall fun t ht ↦ hsector t (Ioc_subset_Icc_self ht))
      ((continuous_const.mul (Complex.continuous_im.comp hc)).intervalIntegrable _ _)
  have he : (∫ t in (4 - s)..0, (upperTrace B s t).im) =
      (∫ t in (4 - s)..0, upperTrace B s t).im :=
    intervalIntegral.intervalIntegral_im (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, he] at hi
  have hd : 0 ≤ 2 * √(s * (s - 4)) := by positivity
  simp only [partialWave, legendre_zero, Complex.ofReal_one, mul_one,
    Complex.div_ofReal_im, norm_div, Complex.norm_real, Real.norm_of_nonneg hd]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hd

/-- Real physical data force every partial wave to be real. -/
theorem partialWave_im_zero_of_physical {A : Point → ℂ} {B : Trace}
    (h : HasBankValues A B) (hs : 4 ≤ s)
    (hreal : ∀ t ∈ Icc (4 - s) 0, (upperTrace B s t).im = 0) (n : ℕ) :
    (partialWave B n s).im = 0 := by
  let f := fun t : ℝ ↦ upperTrace B s t * (legendre n (1 + 2 * t / (s - 4)) : ℂ)
  have hi : IntervalIntegrable f volume (4 - s) 0 := partialWave_intervalIntegrable h n hs
  have he : (∫ t in (4 - s)..0, (f t).im) = (∫ t in (4 - s)..0, f t).im :=
    intervalIntegral.intervalIntegral_im hi
  have hz : (∫ t in (4 - s)..0, (f t).im) = 0 := by
    calc
      _ = ∫ _ in (4 - s)..0, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (sub_nonpos.mpr hs)] at ht
        simp only [f, Complex.mul_im, hreal t ht, Complex.ofReal_im, zero_mul, mul_zero,
          add_zero]
      _ = 0 := by simp
  change ((∫ t in (4 - s)..0, f t) / (↑(2 * √(s * (s - 4))) : ℂ)).im = 0
  rw [Complex.div_ofReal_im, ← he, hz, zero_div]

namespace Background

open scoped ComplexOrder in
/-- The upper chart above threshold has norm 1/√s. -/
theorem chart_norm_above (hs : 17 ≤ s) : ‖chart 17 true s‖ = (√s)⁻¹ := by
  have hn := Complex.zero_le_real.mpr (sub_nonneg.mpr hs)
  have he : Complex.sqrt ((17 : ℂ) - s) = Complex.I * √(s - 17) := by
    rw [show (17 : ℂ) - s = -((s - 17 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_neg_of_nonneg hn, Complex.sqrt_of_nonneg hn, Complex.ofReal_re]
  have hroot : root 17 true s = -(Complex.I * √(s - 17)) := by
    simp [root, he]
  have hsq : ‖(√17 : ℂ) + root 17 true s‖ ^ 2 = s := by
    rw [Complex.sq_norm, Complex.normSq_apply, hroot]
    simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 17),
      Real.mul_self_sqrt (sub_nonneg.mpr hs), show 17 + (s - 17) = s by ring]
  have hp := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _)] at hp
  rw [chart, norm_inv, hp]

theorem realProfile_half (x : ℝ) : realProfile 17 x ≤ 1 / 2 := by
  have h : (2 : ℝ) ≤ √17 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [realProfile, one_div]
  exact inv_anti₀ (by norm_num) (h.trans (le_add_of_nonneg_right (sqrt_nonneg _)))

/-- At least one of the two nonpositive transfers has this estimate. -/
theorem realProfile_small (hs : 0 < s) (ht : s ≤ 2 * (17 - t)) :
    realProfile 17 t ≤ 2 * (√s)⁻¹ := by
  have hh : 0 ≤ 17 - t := by linarith
  have h : √s ≤ 2 * √(17 - t) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hh]
    linarith
  rw [realProfile, ← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith [sqrt_nonneg 17]

/-- This is the only estimate that requires separation from the delayed threshold. -/
theorem inv_sqrt_le (hs : 35 / 2 ≤ s) : (√s)⁻¹ ≤ 6 * (√(s - 17) / s) := by
  have hs₀ : 0 < s := by linarith
  have hh : 0 ≤ s - 17 := by linarith
  have he : (√s)⁻¹ * s = √s := by
    rw [inv_mul_eq_iff_eq_mul₀ (sqrt_pos.mpr hs₀).ne', Real.mul_self_sqrt hs₀.le]
  rw [← mul_div_assoc, le_div_iff₀ hs₀, he]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hh]
  linarith

theorem trace_norm_le (ht : t ∈ Icc (4 - s) 0) :
    ‖upperTrace (channelProductBanks (chart 17)) s t‖ ≤
      ‖chart 17 true s‖ * (realProfile 17 t + realProfile 17 (4 - s - t)) +
      realProfile 17 t * realProfile 17 (4 - s - t) := by
  have hT : (4 : ℝ) ≤ 17 := by norm_num
  rw [trace_product hT ht]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (realProfile_pos hT t).le,
    Real.norm_of_nonneg (realProfile_pos hT (4 - s - t)).le]
  ring

/-- The subtraction-free S-wave sector on the physical interval. -/
theorem physical_sector (hs : 35 / 2 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    ‖upperTrace (channelProductBanks (chart 17)) s t‖ ≤
      18 * (upperTrace (channelProductBanks (chart 17)) s t).im := by
  have hT : (4 : ℝ) ≤ 17 := by norm_num
  have hs₀ : 0 < s := by linarith
  have hsT : 17 ≤ s := by linarith
  have ha := (realProfile_pos hT t).le
  have hb := (realProfile_pos hT (4 - s - t)).le
  have hmul : realProfile 17 t * realProfile 17 (4 - s - t) ≤
      2 * (√s)⁻¹ * (realProfile 17 t + realProfile 17 (4 - s - t)) := by
    by_cases h : s ≤ 2 * (17 - t)
    · exact mul_le_mul (realProfile_small hs₀ h) (le_add_of_nonneg_left ha) hb (by positivity)
    · rw [mul_comm (realProfile 17 t)]
      have hu : s ≤ 2 * (17 - (4 - s - t)) := by linarith
      exact mul_le_mul (realProfile_small hs₀ hu) (le_add_of_nonneg_right hb) ha (by positivity)
  refine (trace_norm_le ht).trans ?_
  rw [chart_norm_above hsT, absorption hT hsT ht]
  linarith only [hmul, mul_le_mul_of_nonneg_right (inv_sqrt_le hs) (add_nonneg ha hb)]

theorem transfer_sector (hs : 35 / 2 ≤ s) (ht : 4 < t) :
    ‖transferJump (channelProductBanks (chart 17)) s t‖ ≤
      18 * (transferJump (channelProductBanks (chart 17)) s t).im := by
  have hT : (4 : ℝ) ≤ 17 := by norm_num
  have hs₀ : 0 < s := by linarith
  have hsT : 17 ≤ s := by linarith
  have ht₀ : 0 < t := by linarith
  have hu : s ≤ 2 * (17 - (4 - s - t)) := by linarith
  rw [product_transfer_im hT hsT ht, product_transfer hT (hT.trans hsT) ht, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ √(t - 17) / t)]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [chart_norm_above hsT, Complex.norm_real,
    Real.norm_of_nonneg (realProfile_pos hT _).le]
  have hw := (add_le_add le_rfl (realProfile_small hs₀ hu) :
    (√s)⁻¹ + realProfile 17 (4 - s - t) ≤ (√s)⁻¹ + 2 * (√s)⁻¹)
  have hm : 0 ≤ √(t - 17) / t := by positivity
  linarith only [mul_le_mul_of_nonneg_right hw hm,
    mul_le_mul_of_nonneg_right (inv_sqrt_le hs) hm]

theorem upperTrace_norm (ht : t ∈ Icc (4 - s) 0) :
    ‖upperTrace (channelProductBanks (chart 17)) s t‖ ≤ 2 := by
  have hT : (4 : ℝ) ≤ 17 := by norm_num
  refine (trace_norm_le ht).trans ?_
  have hc : ‖chart 17 true s‖ ≤ 1 := by
    rw [chart, norm_inv]
    exact inv_le_one_of_one_le₀ (denom_ge hT true s)
  have ha := (realProfile_pos hT t).le
  have hb := (realProfile_pos hT (4 - s - t)).le
  have h₁ := mul_le_mul hc (add_le_add (realProfile_half t) (realProfile_half (4 - s - t)))
    (add_nonneg ha hb) zero_le_one
  have h₂ := mul_le_mul (realProfile_half t) (realProfile_half (4 - s - t)) hb
    (by norm_num)
  exact (add_le_add h₁ h₂).trans (by norm_num)

/-- Uniformity in both the energy and the degree, including odd waves. -/
theorem wave_norm_le_one (hs : 4 ≤ s) (n : ℕ) :
    ‖partialWave (channelProductBanks (chart 17)) n s‖ ≤ 1 := by
  have hs₀ : 0 < s := by linarith
  let f := fun z : ℝ ↦ upperTrace (channelProductBanks (chart 17)) s
    ((s - 4) / 2 * (z - 1)) * (legendre n z : ℂ)
  have hi : ‖∫ z in (-1 : ℝ)..1, f z‖ ≤ 2 * |(1 : ℝ) - -1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨hz.1.le, hz.2⟩
    have ht : (s - 4) / 2 * (z - 1) ∈ Icc (4 - s) 0 := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hz'.1)]
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hz'.2)
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_le_one n hz')).trans (upperTrace_norm ht)
  norm_num at hi
  rw [partialWave_rescale _ n hs]
  change ‖(↑(√((s - 4) / s) / 4) : ℂ) * ∫ z in (-1 : ℝ)..1, f z‖ ≤ 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hv : √((s - 4) / s) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hs₀).mpr (by linarith))
  linarith only [mul_le_mul_of_nonneg_left hi (sqrt_nonneg ((s - 4) / s)), hv]

theorem wave_sector (hs : 35 / 2 ≤ s) (hn : Even n) :
    ‖partialWave (channelProductBanks (chart 17)) n s‖ ≤
      18 * (partialWave (channelProductBanks (chart 17)) n s).im := by
  have hs₄ : 4 < s := by linarith
  have h := product_amplitude (by norm_num : (4 : ℝ) ≤ 17)
  by_cases hn₀ : n = 0
  · subst n
    exact norm_sWave_le_physical_sector h.boundary hs₄ (fun _ ht ↦ physical_sector hs ht)
  have hn₂ : 2 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    omega
  exact h.norm_le_transfer_sector le_rfl (by norm_num) hs₄ hn hn₂
    (fun _ ht ↦ transfer_sector hs ht)

/-- All three seed obligations for G alone. Its forward absorption still
decays, so this does not supply the Froissart part of the full seed. -/
theorem seedInput : SeedInput (channelProductBanks (chart 17)) 18 := by
  refine ⟨?_, fun _ hs _ hn ↦ (wave_pos hs hn).le, ?_⟩
  · intro s hs n _
    have hT : (4 : ℝ) ≤ 17 := by norm_num
    exact partialWave_im_zero_of_physical (product_block hT).boundary hs.1.le
      (fun _ ht ↦ (positive_below hT hs.2 ht).2) n
  · intro s hs n hn
    rw [sq]
    exact (mul_le_of_le_one_right (norm_nonneg _) (wave_norm_le_one (by linarith) n)).trans
      (wave_sector hs.le hn)

/-! ## Comparison with the three logarithmic terms -/

/-- Banks of the explicit product part only. -/
abbrev productTrace : Trace := channelProductBanks (chart 17)

variable {K D E M C κ p Y : ℝ} {A : Point → ℂ} {B : Trace}

/-- The physical norm bound makes G invisible in the leading optical coefficient. -/
theorem forward_zero :
    Tendsto (fun s ↦ crossSection productTrace s / (log s) ^ 2) atTop (𝓝 0) := by
  apply crossSection_negligible
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
  exact (upperTrace_norm (show (0 : ℝ) ∈ Icc (4 - s) 0 from
    ⟨sub_nonpos.mpr hs, le_rfl⟩)).trans (by linarith)

theorem forward_add {L : ℝ} (κ : ℝ)
    (h : Tendsto (fun s ↦ crossSection B s / (log s) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun s ↦ crossSection (κ • productTrace + B) s / (log s) ^ 2) atTop (𝓝 L) := by
  have ht := (forward_zero.const_mul κ).add h
  rw [mul_zero, zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun s ↦ (forward_scale_add productTrace B κ s).symm)

theorem amplitude_add (h : Amplitude p A B) (hp : 0 ≤ p) (κ : ℝ) :
    Amplitude p (κ • channelProduct (profile 17) + A) (κ • productTrace + B) := by
  have hg := product_amplitude (by norm_num : (4 : ℝ) ≤ 17)
  have hg' : Amplitude p (channelProduct (profile 17)) productTrace :=
    ⟨hg.toAnalyticBlock.mono hp, hg.crossing⟩
  exact (hg'.smul κ).add h

theorem added_wave (h : HasBankValues A B) (κ : ℝ) (hs : 4 ≤ s) (n : ℕ) :
    partialWave (κ • productTrace + B) n s =
      (κ : ℂ) * partialWave productTrace n s + partialWave B n s :=
  partialWave_scale_add (product_block (by norm_num : (4 : ℝ) ≤ 17)).boundary h κ n hs

/-- A lower comparison, including a possible negative wave, suffices for strict
positivity. The two summands are the actual projections of the same sum of banks. -/
theorem added_im_lower (h : HasBankValues A B) (κ : ℝ) (hs : 4 ≤ s) (n : ℕ)
    (hl : -K * (partialWave productTrace n s).im ≤ (partialWave B n s).im) :
    (κ - K) * (partialWave productTrace n s).im ≤
      (partialWave (κ • productTrace + B) n s).im := by
  rw [added_wave h κ hs, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  linarith only [hl]

theorem added_wave_pos (h : HasBankValues A B) (hκ : K < κ) (hs : 17 < s) (hn : Even n)
    (hl : -K * (partialWave productTrace n s).im ≤ (partialWave B n s).im) :
    0 < (partialWave (κ • productTrace + B) n s).im :=
  (mul_pos (sub_pos.mpr hκ) (wave_pos hs hn)).trans_le
    (added_im_lower h κ (by linarith) n hl)

/-- On the early interval no comparison outside that interval is used. -/
theorem added_early_seed (h : HasBankValues A B) (hκ : K < κ)
    (hl : ∀ s ∈ Icc (35 / 2 : ℝ) 22, ∀ n : ℕ, Even n →
      -K * (partialWave productTrace n s).im ≤ (partialWave B n s).im) :
    ∃ q : ℝ, 0 < q ∧ ∀ s ∈ Icc (35 / 2 : ℝ) 22, ∀ n : ℕ, Even n →
      q * exp (-(n : ℝ) * Rate.α s (171 / 10)) ≤
        (partialWave (κ • productTrace + B) n s).im := by
  obtain ⟨q, hq, hmin⟩ := early_seed
  refine ⟨(κ - K) * q, mul_pos (sub_pos.mpr hκ) hq, ?_⟩
  intro s hs n hn
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hmin s hs n hn)
    (sub_nonneg.mpr hκ.le)).trans (added_im_lower h κ (by linarith [hs.1]) n (hl s hs n hn))

/-- A sector bound and a uniform absorptive cap give the quadratic estimate
with exactly the factor used in the delayed-seed note. -/
theorem sector_square {z : ℂ} (h₀ : 0 ≤ z.im) (hm : z.im ≤ M)
    (hc : |z.re| ≤ C * z.im) :
    ‖z‖ ^ 2 ≤ M * (1 + C ^ 2) * z.im := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, mul_pow] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  linarith only [h, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm h₀)
    (show 0 ≤ 1 + C ^ 2 by positivity)]

private theorem square_add (z w : ℂ) :
    ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
  nlinarith only [h, sq_nonneg (‖z‖ - ‖w‖)]

/-- Apply the high-energy comparison to the direct pair d and the crossed
wave w. Only the actual sum needs a uniform bound in the next step. -/
theorem split_sector {d w g : ℂ} (hm : 0 ≤ M) (hd : 0 ≤ d.im) (hd' : d.im ≤ M)
    (hc : |d.re| ≤ C * d.im) (hw : ‖w‖ ≤ K * g.im)
    (hg : 0 ≤ g.im) (hg' : g.im ≤ 1) :
    -K * g.im ≤ (d + w).im ∧
      ‖d + w‖ ^ 2 ≤ 2 * (M * (1 + C ^ 2)) * ((d + w).im + K * g.im) +
        2 * K ^ 2 * g.im := by
  have hi : -(K * g.im) ≤ w.im := (abs_le.mp ((Complex.abs_im_le_norm w).trans hw)).1
  have hj : d.im ≤ (d + w).im + K * g.im := by
    rw [Complex.add_im]
    linarith only [hi]
  have h₁ := (sector_square hd hd' hc).trans
    (mul_le_mul_of_nonneg_left hj (by positivity))
  have h₂ : ‖w‖ ^ 2 ≤ K ^ 2 * g.im := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans ?_
    rw [mul_pow, sq g.im]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg hg') (sq_nonneg _)
  exact ⟨by linarith only [hd, hj], by linarith only [square_add d w, h₁, h₂]⟩

/-- K controls the loss of absorption. D and E bound the squared wave by
the corrected absorption and the reference absorption respectively. -/
structure Comparison (B : Trace) (K D E : ℝ) : Prop where
  nonneg : 0 ≤ K
  first : 0 ≤ D
  second : 0 ≤ E
  real : ∀ s ∈ Ioc (4 : ℝ) 17, ∀ n : ℕ, Even n → (partialWave B n s).im = 0
  lower : ∀ s : ℝ, 17 < s → ∀ n : ℕ, Even n →
    -K * (partialWave productTrace n s).im ≤ (partialWave B n s).im
  square : ∀ s : ℝ, 35 / 2 < s → ∀ n : ℕ, Even n →
    ‖partialWave B n s‖ ^ 2 ≤ D * ((partialWave B n s).im +
      K * (partialWave productTrace n s).im) + E * (partialWave productTrace n s).im

/-- Split the comparison at a fixed energy. Below Y the unknown wave can be
signed. Above Y it is the sum of a direct sector and a smaller crossed term. -/
theorem Comparison.of_split (hY : 35 / 2 ≤ Y) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hr : ∀ s ∈ Ioc (4 : ℝ) 17, ∀ n : ℕ, Even n → (partialWave B n s).im = 0)
    (hl : ∀ s ∈ Ioc (17 : ℝ) Y, ∀ n : ℕ, Even n →
      -K * (partialWave productTrace n s).im ≤ (partialWave B n s).im)
    (hb : ∀ s ∈ Ioc (35 / 2 : ℝ) Y, ∀ n : ℕ, Even n →
      ‖partialWave B n s‖ ^ 2 ≤ E * (partialWave productTrace n s).im)
    (hh : ∀ s : ℝ, Y < s → ∀ n : ℕ, Even n → ∃ d w : ℂ,
      partialWave B n s = d + w ∧ 0 ≤ d.im ∧ d.im ≤ M ∧ |d.re| ≤ C * d.im ∧
      ‖w‖ ≤ K * (partialWave productTrace n s).im) :
    Comparison B K (2 * (M * (1 + C ^ 2))) (max E (2 * K ^ 2)) := by
  let D := 2 * (M * (1 + C ^ 2))
  have hD : 0 ≤ D := by unfold D; positivity
  have high (s : ℝ) (hs : Y < s) (n : ℕ) (hn : Even n) :
      -K * (partialWave productTrace n s).im ≤ (partialWave B n s).im ∧
      ‖partialWave B n s‖ ^ 2 ≤ D * ((partialWave B n s).im +
        K * (partialWave productTrace n s).im) + 2 * K ^ 2 * (partialWave productTrace n s).im := by
    obtain ⟨d, w, he, hd, hd', hc, hw⟩ := hh s hs n hn
    rw [he]
    exact split_sector hM hd hd' hc hw (wave_pos (by linarith : 17 < s) hn).le
      ((Complex.im_le_norm _).trans (wave_norm_le_one (by linarith) n))
  refine ⟨hK, hD, le_max_of_le_right (by positivity), hr, ?_, ?_⟩
  · intro s hs n hn
    rcases le_or_gt s Y with h | h
    · exact hl s ⟨hs, h⟩ n hn
    · exact (high s h n hn).1
  intro s hs n hn
  have hs' : 17 < s := by linarith
  have hg := (wave_pos hs' hn).le
  rcases le_or_gt s Y with h | h
  · have hin := hl s ⟨hs', h⟩ n hn
    have hnon : 0 ≤ (partialWave B n s).im + K * (partialWave productTrace n s).im := by
      linarith only [hin]
    exact (hb s ⟨hs, h⟩ n hn).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hg).trans
        (le_add_of_nonneg_left (mul_nonneg hD hnon)))
  · exact (high s h n hn).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hg))

/-- One constant, independent of energy and spin, for the two waves added
with coefficient κ. The explicit product satisfies the quadratic bound 18. -/
def sectorConstant (K D E κ : ℝ) : ℝ :=
  2 * D + 2 * (E + 18 * κ ^ 2) / (κ - K)

theorem sector_add {z g : ℂ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hκ : K < κ) (hg : 0 ≤ g.im) (hg' : ‖g‖ ^ 2 ≤ 18 * g.im)
    (hl : -K * g.im ≤ z.im) (hb : ‖z‖ ^ 2 ≤ D * (z.im + K * g.im) + E * g.im) :
    ‖(κ : ℂ) * g + z‖ ^ 2 ≤ sectorConstant K D E κ * ((κ : ℂ) * g + z).im := by
  have hd := sub_pos.mpr hκ
  have hk := hK.trans hκ.le
  have h₁ : (κ - K) * g.im ≤ κ * g.im + z.im := by linarith only [hl]
  have h₂ : z.im + K * g.im ≤ κ * g.im + z.im := by
    linarith only [mul_le_mul_of_nonneg_right hκ.le hg]
  have hc : 0 ≤ 2 * (E + 18 * κ ^ 2) / (κ - K) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h₁ hc
  rw [← mul_assoc, div_mul_cancel₀ _ hd.ne'] at hmul
  have hadd := square_add ((κ : ℂ) * g) z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk, mul_pow] at hadd
  rw [sectorConstant, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  linarith only [hadd, hmul, hb, mul_le_mul_of_nonneg_left h₂ hD,
    mul_le_mul_of_nonneg_left hg' (sq_nonneg κ)]

/-- The actual sum of banks has exactly the real, positivity and quadratic
fields required by the global assembly theorem. -/
theorem Comparison.seedInput_add (hc : Comparison B K D E) (h : HasBankValues A B)
    (hκ : K < κ) :
    SeedInput (κ • productTrace + B) (sectorConstant K D E κ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs n hn
    rw [added_wave h κ hs.1.le n, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, seedInput.real s hs n hn, hc.real s hs n hn]
    ring
  · intro s hs n hn
    exact (added_wave_pos h hκ hs hn (hc.lower s hs n hn)).le
  · intro s hs n hn
    have hs' : 17 < s := by linarith
    rw [added_wave h κ (by linarith) n]
    exact sector_add hc.nonneg hc.first hc.second hκ (wave_pos hs' hn).le
      (seedInput.sector s hs n hn) (hc.lower s hs' n hn) (hc.square s hs n hn)

/-- One composite amplitude and the same trace supply the early exponential
bound, late strict positivity, the global seed input and the optical limit.
All analytic and comparison hypotheses refer to the other seed summand. -/
theorem Comparison.assemble (hc : Comparison B K D E) (h : Amplitude p A B)
    (hp : 0 ≤ p) (hκ : K < κ) {L : ℝ}
    (hl : Tendsto (fun s ↦ crossSection B s / (log s) ^ 2) atTop (𝓝 L)) :
    Amplitude p (κ • channelProduct (profile 17) + A) (κ • productTrace + B) ∧
    SeedInput (κ • productTrace + B) (sectorConstant K D E κ) ∧
    (∀ s : ℝ, 17 < s → ∀ n : ℕ, Even n → 0 < (partialWave (κ • productTrace + B) n s).im) ∧
    (∃ q : ℝ, 0 < q ∧ ∀ s ∈ Icc (35 / 2 : ℝ) 22, ∀ n : ℕ, Even n →
      q * exp (-(n : ℝ) * Rate.α s (171 / 10)) ≤ (partialWave (κ • productTrace + B) n s).im) ∧
    Tendsto (fun s ↦ crossSection (κ • productTrace + B) s / (log s) ^ 2) atTop (𝓝 L) := by
  exact ⟨amplitude_add h hp κ, hc.seedInput_add h.boundary hκ,
    fun s hs n hn ↦ added_wave_pos h.boundary hκ hs hn (hc.lower s hs n hn),
    added_early_seed h.boundary hκ (fun s hs n hn ↦ hc.lower s (by linarith [hs.1]) n hn),
    forward_add κ hl⟩

end Background

end Froissart
