module

public import Froissart.Orthogonal
public import Froissart.ScalarOperator
public import Froissart.Wave
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribed S-wave defect for the actual crossing lift

The real and imaginary parts below are projections of one bank, with the
normalizations in the frozen Atlas definition. The reserve e remains part of
the observed imaginary wave. The compact lift does not alter absorption
of any higher wave or the high-energy cross section.
-/

@[expose] public section

noncomputable section

namespace Froissart.Scalar.Window

open BoundedHolder Set MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable (D : Window)

theorem amplitude_spec (Z : D.Data) {p : ℝ} (hp : 0 ≤ p) :
    Amplitude p (D.amplitude Z) (D.trace Z) :=
  ⟨(D.analyticBlock Z).mono hp, fun q _ ↦ D.crossing Z q⟩

theorem sample_im (Z : D.Data) {s z : ℝ} (hs : 4 ≤ s) (hz : z ∈ Icc (-1 : ℝ) 1) :
    (D.sample Z s z).im = Real.pi * (D.density Z s).re := by
  have ht : (s - 4) / 2 * (z - 1) ∈ Icc (4 - s) 0 := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hz.1)]
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hz.2)
  exact (upperTrace_channelBanks_im (D.agree Z) (fun w _ ↦ D.hermitian Z w) hs ht).trans
    ((D.regular Z).bank_im (D.density_real Z) s)

theorem upperTrace_im (Z : D.Data) {s : ℝ} (hs : 4 ≤ s) {t : ℝ} (ht : t ∈ Icc (4 - s) 0) :
    (upperTrace (D.trace Z) s t).im = Real.pi * (D.density Z s).re :=
  (upperTrace_channelBanks_im (D.agree Z) (fun w _ ↦ D.hermitian Z w) hs ht).trans
    ((D.regular Z).bank_im (D.density_real Z) s)

/-- Every spin in the given Legendre convention. -/
theorem im_formula (Z : D.Data) (l : ℕ) {s : ℝ} (hs : 4 ≤ s) :
    (partialWave (D.trace Z) l s).im =
      Real.sqrt ((s - 4) / s) / 4 *
        (Real.pi * (D.density Z s).re * ∫ z in (-1 : ℝ)..1, legendre l z) := by
  let F : ℝ → ℂ := fun z ↦ D.sample Z s z * (legendre l z : ℂ)
  have hc : Continuous F :=
    ((continuous_upperTrace (D.analyticBlock Z).boundary hs).comp
      (show Continuous fun z : ℝ ↦ (s - 4) / 2 * (z - 1) by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_legendre l))
  have hi : (∫ z in (-1 : ℝ)..1, F z).im = ∫ z in (-1 : ℝ)..1, (F z).im :=
    (intervalIntegral.intervalIntegral_im (hc.intervalIntegrable _ _)).symm
  rw [partialWave_rescale _ _ hs]
  change ((↑(Real.sqrt ((s - 4) / s) / 4) : ℂ) * ∫ z in (-1 : ℝ)..1, F z).im = _
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hi,
      ← intervalIntegral.integral_const_mul (Real.pi * (D.density Z s).re)]
  refine congrArg (Real.sqrt ((s - 4) / s) / 4 * ·) (intervalIntegral.integral_congr fun z hz ↦ ?_)
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
  simp only [F, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re,
    D.sample_im Z hs hz]

theorem im_higher (Z : D.Data) {l : ℕ} (hl : 0 < l) {s : ℝ} (hs : 4 ≤ s) :
    (partialWave (D.trace Z) l s).im = 0 := by
  have hp : (∫ z in (-1 : ℝ)..1, legendre l z) = 0 := by
    have h := integral_mul_legendre_zero 1 (n := l)
      (by rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr hl)
    simpa only [Polynomial.eval_one, one_mul] using h
  rw [D.im_formula Z _ hs, hp, mul_zero, mul_zero]

theorem im_sWave (Z : D.Data) (s : Band D.H) :
    (partialWave (D.trace Z) 0 s).im = phaseSq s.val * value Z s := by
  rw [D.im_formula Z 0 s.property.1, density_on, Complex.ofReal_re]
  simp only [legendre_zero, intervalIntegral.integral_const, smul_eq_mul]
  rw [show phaseSq s.val = Real.sqrt ((s.val - 4) / s.val) ^ 2 from weight_apply D.μ s]
  field_simp [Real.pi_ne_zero]
  ring

theorem re_sWave (Z : D.Data) (s : Band D.H) :
    (partialWave (D.trace Z) 0 s).re =
      Real.sqrt ((s.val - 4) / s.val) * value (D.T Z) s := by
  rw [partialWave_rescale _ _ s.property.1, D.T_apply]
  simp only [legendre_zero, Complex.ofReal_one, mul_one, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
  unfold realProjection sample
  ring

theorem high_no_absorption (Z : D.Data) {s : ℝ} (hs : D.stop ≤ s)
    {t : ℝ} (ht : t ∈ Icc (4 - s) 0) :
    (upperTrace (D.trace Z) s t).im = 0 := by
  have h := D.hH.trans (D.stop_le.le.trans hs)
  rw [D.upperTrace_im Z h ht]
  simp [density_eq, D.cutoff_zero hs]

theorem high_crossSection (Z : D.Data) (B : Bank → Point → ℂ)
    {s : ℝ} (hs : D.stop ≤ s) :
    crossSection (B + D.trace Z) s = crossSection B s := by
  have hh := D.hH.trans (D.stop_le.le.trans hs)
  have ht : (0 : ℝ) ∈ Icc (4 - s) 0 := ⟨sub_nonpos.mpr hh, le_rfl⟩
  rw [crossSection, crossSection, show upperTrace (B + D.trace Z) s 0 =
    upperTrace B s 0 + upperTrace (D.trace Z) s 0 by rfl, Complex.add_im,
    D.high_no_absorption Z hs ht, add_zero]

variable {A : Point → ℂ} {B : Bank → Point → ℂ} {b d e : D.Data} {δ : ℝ}

/-- Actual normalized background data on `[4,H]`. These are the hypotheses
to be supplied by the delayed seed and the two-subtraction reconstruction. -/
structure Background (B : Bank → Point → ℂ) (b d e : D.Data) : Prop where
  real_part : ∀ s : Band D.H, (partialWave B 0 s).re =
    Real.sqrt ((s.val - 4) / s.val) * value b s
  imaginary_part : ∀ s : Band D.H, (partialWave B 0 s).im =
    phaseSq s.val * (value e s + value d s)

/-- The reserved defect is obtained by correcting the same boundary function
that defines the partial waves. No assumption on its completed projection is used. -/
theorem corrected_defect (hA : HasBankValues A B) (hbg : D.Background B b d e)
    (hb : ‖b - D.T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold D.T (weight D.μ D.H))
    (s : Band D.H) :
    let a := partialWave (B + D.trace (lift hb he hδ)) 0 s
    a.im - ‖a‖ ^ 2 = phaseSq s.val * value e s := by
  dsimp only
  rw [partialWave_add hA (D.analyticBlock _).boundary 0 s.property.1]
  refine lift_defect hb he hδ s _ ?_ ?_
  · rw [Complex.add_re, hbg.real_part s, D.re_sWave, ← mul_add]
    rfl
  · rw [Complex.add_im, hbg.imaginary_part s, D.im_sWave, ← mul_add, add_assoc]
    rfl

/-- Assemble the S-wave stage. Higher waves have unchanged absorption, so no
elasticity of their real part is claimed here. -/
theorem complete {p : ℝ} (hp : 0 ≤ p) (hA : Amplitude p A B)
    (hbg : D.Background B b d e)
    (hb : ‖b - D.T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold D.T (weight D.μ D.H)) :
    ∃ Z : D.Data, ‖Z‖ ≤ radius (weight D.μ D.H) δ + ‖d‖ ∧
      Amplitude p (A + D.amplitude Z) (B + D.trace Z) ∧
      (∀ s : Band D.H, let a := partialWave (B + D.trace Z) 0 s; a.im - ‖a‖ ^ 2 = phaseSq s.val * value e s) ∧
      (∀ l : ℕ, 0 < l → ∀ s : ℝ, 4 ≤ s →
        (partialWave (B + D.trace Z) l s).im = (partialWave B l s).im) ∧
      (∀ s : ℝ, D.stop ≤ s → crossSection (B + D.trace Z) s = crossSection B s) := by
  refine ⟨lift hb he hδ, lift_norm_le hb he hδ, hA.add (D.amplitude_spec _ hp),
    D.corrected_defect hA.boundary hbg hb he hδ, ?_, fun _ hs ↦ D.high_crossSection _ _ hs⟩
  intro l hl s hs
  rw [partialWave_add hA.boundary (D.analyticBlock _).boundary l hs,
    Complex.add_im, D.im_higher _ hl hs, add_zero]

end Froissart.Scalar.Window

/-!
## Absolute high-energy bound, uniform in the spin

The direct channel is at distance at least s/2 from the support. The two
crossed channels are integrated instead of estimating them by a supremum.
Their norms give one logarithm each. This controls absolute size and leaves
the relative inelastic margin to the double-spectral analysis.
-/

namespace Froissart.Scalar.Window

open Set MeasureTheory Filter
open scoped Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable (D : Window)

def mass (Z : D.Data) := ∫ x, ‖D.density Z x‖

theorem mass_nonneg (Z : D.Data) : 0 ≤ D.mass Z := integral_nonneg fun _ ↦ norm_nonneg _

theorem dispersive_left (Z : D.Data) {t : ℝ} (ht : t < 4) :
    ‖D.dispersive Z t‖ ≤ (4 - t)⁻¹ * D.mass Z := by
  refine Cauchy.norm_transform_le_of_dist (D.density_integrable Z) (sub_pos.mpr ht)
    fun x hx ↦ ?_
  have h := (D.density_support Z (subset_tsupport _ hx)).1
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (sub_le_sub_right h _).trans (le_abs_self _)

theorem dispersive_right (Z : D.Data) {s : ℝ} (hs : D.stop < s) :
    ‖D.dispersive Z s‖ ≤ (s - D.stop)⁻¹ * D.mass Z := by
  refine Cauchy.norm_transform_le_of_dist (D.density_integrable Z) (sub_pos.mpr hs)
    fun x hx ↦ ?_
  have h := (D.density_support Z (subset_tsupport _ hx)).2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private def rowMajorant (s t : ℝ) := (s - D.stop)⁻¹ + (4 - t)⁻¹ + (s + t)⁻¹

private theorem majorant_integrable {s : ℝ} (hs : 4 ≤ s) :
    IntervalIntegrable (D.rowMajorant s) volume (4 - s) 0 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (sub_nonpos.mpr hs)]
  unfold rowMajorant
  refine (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).inv₀ ?_)).add
    ((continuousOn_const.add continuousOn_id).inv₀ ?_)
  · intro t ht
    change (4 : ℝ) - t ≠ 0
    linarith [ht.2]
  · intro t ht
    change s + t ≠ 0
    linarith [ht.1]

private theorem majorant_integral {s : ℝ} (hs : 2 * D.stop ≤ s) :
    (∫ t in (4 - s)..0, D.rowMajorant s t) ≤ 2 * (1 + Real.log s) := by
  have hlo := D.hH.trans D.stop_le.le
  have hsr : D.stop < s := by linarith
  have hs₀ : 0 < s := by linarith
  have hL : 4 - s ≤ 0 := by linarith
  have ht : IntervalIntegrable (fun t : ℝ ↦ (4 - t)⁻¹) volume (4 - s) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    refine (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ ?_
    change (4 : ℝ) - t ≠ 0
    linarith [ht.2]
  have hu : IntervalIntegrable (fun t : ℝ ↦ (s + t)⁻¹) volume (4 - s) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    refine (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ ?_
    change s + t ≠ 0
    linarith [ht.1]
  have h₁ : (s - 4) * (s - D.stop)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr hsr)]
    linarith
  have h₂ : Real.log (s / 4) ≤ Real.log s :=
    Real.log_le_log (by positivity) (by linarith)
  unfold rowMajorant
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add ht) hu,
    intervalIntegral.integral_add intervalIntegrable_const ht, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x⁻¹) 4,
    intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x⁻¹) s, sub_zero, sub_sub_cancel,
    show s + (4 - s) = 4 by ring, add_zero, integral_inv_of_pos (by norm_num) hs₀]
  linarith only [h₁,h₂]

private theorem majorant_dominates (Z : D.Data) {s t : ℝ} (hs : D.stop < s)
    (ht : t ∈ Icc (4 - s) 0) :
    ‖upperTrace (D.trace Z) s t‖ ≤ D.rowMajorant s t * D.mass Z := by
  have hs₄ := D.hH.trans (D.stop_le.le.trans hs.le)
  rw [show D.trace Z = channelBanks (D.lips Z) by rfl,
    upperTrace_channelBanks (D.agree Z) hs₄ ht]
  have h : (s : ℂ) ∉ ((↑) : ℝ → ℂ) '' tsupport (D.density Z) := by
    rintro ⟨x,hx,hxs⟩
    have he := Complex.ofReal_injective hxs
    exact hs.not_ge (he ▸ (D.density_support Z hx).2)
  have h0 : D.lips Z true s = D.dispersive Z s :=
    Cauchy.bank_off (D.density_integrable Z) (D.density_compact Z) true h
  rw [h0]
  have hu : 4 - s - t < 4 := by linarith [ht.1]
  have hu' := D.dispersive_left Z hu
  rw [show 4 - (4 - s - t) = s + t by ring] at hu'
  unfold rowMajorant
  rw [add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (D.dispersive_right Z hs) (D.dispersive_left Z (by linarith [ht.2])))) hu')

/-- A bound independent of `l`: the compact lift is absolutely small at high energy.
The constant uses the actual density mass, bounded by `density_mass`. -/
theorem wave_tail (Z : D.Data) (l : ℕ) {s : ℝ} (hs : 2 * D.stop ≤ s) :
    ‖partialWave (D.trace Z) l s‖ ≤ 2 * (1 + Real.log s) * D.mass Z / s := by
  have hlo := D.hH.trans D.stop_le.le
  have hs₁ : D.stop < s := by linarith
  have hs₀ : 0 < s := by linarith
  have hs₄ : 4 < s := by linarith
  have hd : s ≤ 2 * Real.sqrt (s * (s - 4)) := by
    have hsq := Real.sq_sqrt (show 0 ≤ s * (s - 4) from mul_nonneg hs₀.le (sub_nonneg.mpr hs₄.le))
    nlinarith [Real.sqrt_nonneg (s * (s - 4)), mul_nonneg hs₀.le (show 0 ≤ s - 8 by linarith)]
  have hi : ‖∫ t in (4 - s)..0, upperTrace (D.trace Z) s t *
      (legendre l (1 + 2 * t / (s - 4)) : ℂ)‖ ≤
      ∫ t in (4 - s)..0, D.rowMajorant s t * D.mass Z := by
    refine intervalIntegral.norm_integral_le_of_norm_le (sub_nonpos.mpr hs₄.le)
      (Eventually.of_forall fun t ht ↦ ?_) ((D.majorant_integrable hs₄.le).mul_const _)
    have hz : 1 + 2 * t / (s - 4) ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · have hh : -2 ≤ 2 * t / (s - 4) :=
          (le_div_iff₀ (sub_pos.mpr hs₄)).mpr (by linarith [ht.1])
        linarith
      · exact add_le_of_nonpos_right
          (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (sub_nonneg.mpr hs₄.le))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_legendre_le_one _ hz)).trans
      (D.majorant_dominates Z hs₁ ⟨ht.1.le, ht.2⟩)
  rw [intervalIntegral.integral_mul_const] at hi
  rw [partialWave, norm_div, Complex.norm_real, Real.norm_of_nonneg (hs₀.le.trans hd)]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hs₀ hd).trans
    (div_le_div_of_nonneg_right (hi.trans
      (mul_le_mul_of_nonneg_right (D.majorant_integral hs) (D.mass_nonneg Z))) hs₀.le)

end Froissart.Scalar.Window

namespace Froissart.Scalar

open BoundedHolder Set MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Averaging a Hölder bank on a bounded physical band supplies the normalized
real profile itself. This conclusion does not divide by v at the threshold.
The additional v in the imaginary profile needs separate spectral estimates. -/
theorem exists_real_profile {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : HasBankValues A B) (H : ℝ) :
    ∃ μ : HolderExponent, μ.val ≤ 1 / 2 ∧ ∃ b : Profile μ H, ∀ s : Band H,
      (partialWave B 0 s).re = Real.sqrt ((s.val - 4) / s.val) * value b s := by
  obtain ⟨ν, hν, hν', hH⟩ := h.holder
  let μ : HolderExponent := ⟨ν, hν, by linarith⟩
  let b₀ : Bank := fun _ ↦ true
  let point := fun (s : Band H) (z : ℝ) ↦
    ((s.val : ℂ), (↑((s.val - 4) / 2 * (z - 1)) : ℂ))
  let K : Set Point := range (fun p : Band H × Icc (-1 : ℝ) 1 ↦ point p.1 p.2.val)
  have hk : IsCompact K := by
    unfold K
    apply isCompact_range
    unfold point
    fun_prop
  have hs : K ⊆ closedFace .s b₀ := by
    rintro _ ⟨⟨s,z⟩,rfl⟩
    refine ⟨⟨rfl,s.property.1⟩, ?_⟩
    intro j
    cases j <;> simp [b₀, point, OnSide, coordinate]
  have hm {x : Band H} {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : point x z ∈ K :=
    ⟨(x, ⟨z,hz⟩), rfl⟩
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn ((continuousOn_closedFace h .s b₀).mono hs)
  obtain ⟨C, hC, hK⟩ := hH .s b₀ K hs hk
  let row := fun (s : Band H) (z : ℝ) ↦ B b₀ (point s z)
  let coeff := fun s : Band H ↦ (∫ z in (-1 : ℝ)..1, row s z).re / 4
  have hi (s : Band H) : IntervalIntegrable (row s) volume (-1) 1 :=
    ((continuous_upperTrace h s.property.1).comp
     (show Continuous fun z : ℝ ↦ (s.val - 4) / 2 * (z - 1) by fun_prop)).intervalIntegrable _ _
  have hb (s : Band H) : ‖coeff s‖ ≤ M / 2 := by
    have hn : ‖∫ z in (-1 : ℝ)..1, row s z‖ ≤ M * |(1 : ℝ) - -1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
      have hz : z ∈ Icc (-1 : ℝ) 1 := ⟨hz.1.le, hz.2⟩
      exact hM _ (hm (x := s) hz)
    norm_num at hn
    unfold coeff
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [(Complex.abs_re_le_norm _).trans hn]
  have hh (s t : Band H) : dist (coeff s) (coeff t) ≤ C / 2 * dist s t ^ μ.val := by
    have hn : ‖∫ z in (-1 : ℝ)..1, row s z - row t z‖ ≤ C * dist s t ^ ν * |(1 : ℝ) - -1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
      have hz : z ∈ Icc (-1 : ℝ) 1 := ⟨hz.1.le, hz.2⟩
      rw [← dist_eq_norm]
      refine (hK _ (hm (x := s) hz) _ (hm (x := t) hz)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ?_ hν.le) hC)
      unfold point
      rw [Prod.dist_eq]
      apply max_le
      · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
        exact le_rfl
      · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
        exact Window.angle_dist hz _ _
    rw [intervalIntegral.integral_sub (hi s) (hi t)] at hn
    norm_num at hn
    unfold coeff
    rw [Real.dist_eq, ← sub_div, ← Complex.sub_re, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    change _ ≤ C / 2 * dist s t ^ ν
    linarith only [(Complex.abs_re_le_norm _).trans hn]
  refine ⟨μ, hν', ofBounds μ coeff (div_nonneg hC (by norm_num : (0 : ℝ) ≤ 2)) hb hh, fun s ↦ ?_⟩
  rw [value_ofBounds, partialWave_rescale _ _ s.property.1]
  simp only [legendre_zero, Complex.ofReal_one, mul_one, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change (Real.sqrt ((s.val - 4) / s.val) / 4) * (∫ z in (-1 : ℝ)..1, row s z).re =
    Real.sqrt ((s.val - 4) / s.val) * coeff s
  unfold coeff
  ring

end Froissart.Scalar
