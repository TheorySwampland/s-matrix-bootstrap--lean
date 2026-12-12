module

public import Froissart.RateLow
public import Froissart.ScalarCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real scalar datum of the filtered double spectrum

The global chart estimates used to prove a common Atlas bank exponent lose
regularity. On the physical band [4,35/2] all three energy arguments stay
strictly below 144/7. The original six energy integrals are therefore ordinary
integrals. We use the real-axis transfer estimate at exponent 1/8 before
integration. The same formula applies to an actual difference of profiles.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open Froissart.Rate (Spatial DelayedRows weighted filteredChart filteredBanks chartOrder chartCost
  chartCost_mul chartCost_nonneg realChartCost realChartCost_mul realChartCost_nonneg eighth
  lowTail lowTail_nonneg lowPower transfer_scale_dist delayed_sub)
open Froissart.Reconstruction (energyIntegrand twiceBank compress Density OffSpectrum reconstructedBanks)
open Froissart.Cauchy (real_side)
open Froissart.Scalar.Window (standard speed speed_of_ge)
open Froissart.BoundedHolder (value ofBounds norm_ofBounds_le)

namespace Froissart.TrialReal

abbrev WindowBand := Scalar.Band standard.H

/-- The three real arguments for s ∈ [4,35/2] lie in this common interval. -/
def cell : Set ℝ := Icc (-18) 18

/-- Inverse energy a = 1/y. The remaining factor in K₂ is y⁻³. -/
def scaled (a x : ℝ) : ℝ := x ^ 2 / (1 - a * x)

variable {a x x' t t' y δ : ℝ}

theorem denominator_ge (ha : a ∈ Icc (0 : ℝ) (1 / 20)) (hx : x ∈ cell) :
    1 / 10 ≤ 1 - a * x := by
  have hx' : x ≤ 18 := hx.2
  linarith only [mul_le_mul_of_nonneg_left hx' ha.1, ha.2]

theorem inverse_mem (hy : 144 / 7 < y) : y⁻¹ ∈ Icc (0 : ℝ) (1 / 20) := by
  have hy₀ : 0 < y := by linarith
  refine ⟨(inv_pos.mpr hy₀).le, ?_⟩
  rw [← one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)

theorem abs_mem (hx : x ∈ cell) : |x| ≤ 18 := abs_le.mpr hx

theorem scaled_size (ha : a ∈ Icc (0 : ℝ) (1 / 20)) (hx : x ∈ cell) :
    |scaled a x| ≤ 3240 := by
  have hd := denominator_ge ha hx
  have hx₂ := pow_le_pow_left₀ (abs_nonneg x) (abs_mem hx) 2
  rw [sq_abs] at hx₂
  rw [scaled, abs_div, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by linarith : 0 < 1 - a * x)]
  exact (div_le_div₀ (by norm_num) hx₂ (by norm_num) hd).trans (by norm_num)

theorem scaled_lipschitz (ha : a ∈ Icc (0 : ℝ) (1 / 20)) (hx : x ∈ cell)
    (hx' : x' ∈ cell) :
    |scaled a x - scaled a x'| ≤ 6000 * |x - x'| := by
  have h₁ := denominator_ge ha hx
  have h₂ := denominator_ge ha hx'
  have h₁' : 0 < 1 - a * x := by linarith
  have h₂' : 0 < 1 - a * x' := by linarith
  have hprod := mul_le_mul h₁ h₂ (by norm_num) h₁'.le
  have hxx : |a * x * x'| ≤ 1 / 20 * 18 * 18 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha.1]
    exact mul_le_mul (mul_le_mul ha.2 (abs_mem hx) (abs_nonneg _) (by norm_num))
      (abs_mem hx') (abs_nonneg _) (by norm_num)
  have hb : |x + x' - a * x * x'| ≤ 60 := by
    refine (abs_sub _ _).trans ?_
    exact (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_mem hx) (abs_mem hx'))) hxx).trans
      (by norm_num)
  rw [scaled, scaled, div_sub_div _ _ h₁'.ne' h₂'.ne',
    show x ^ 2 * (1 - a * x') - (1 - a * x) * x' ^ 2 =
      (x - x') * (x + x' - a * x * x') by ring,
    abs_div, abs_mul, abs_of_pos (mul_pos h₁' h₂')]
  have hnum := mul_le_mul_of_nonneg_left hb (abs_nonneg (x - x'))
  exact (div_le_div₀ (by positivity) hnum (by norm_num) hprod).trans_eq (by ring)

/-- For distances above one use the two pointwise bounds. -/
theorem scaled_holder (ha : a ∈ Icc (0 : ℝ) (1 / 20)) (hx : x ∈ cell)
    (hx' : x' ∈ cell) :
    |scaled a x - scaled a x'| ≤ 6500 * |x - x'| ^ eighth := by
  rcases le_total |x - x'| 1 with h | h
  · exact (scaled_lipschitz ha hx hx').trans (mul_le_mul (by norm_num)
      (Real.self_le_rpow_of_le_one (abs_nonneg _) h (by norm_num [eighth]))
      (abs_nonneg _) (by norm_num))
  · refine (abs_sub _ _).trans ?_
    have hp := Real.one_le_rpow h (by norm_num [eighth] : 0 ≤ eighth)
    linarith only [scaled_size ha hx, scaled_size ha hx', hp]

/-! ## Ordinary integral for every ordered pair of real arguments -/

def source (f : ℝ → ℝ → ℝ) (t y : ℝ) : ℂ := filteredChart (weighted f) y true t

def integrand (f : ℝ → ℝ → ℝ) (x t y : ℝ) : ℂ :=
  energyIntegrand (source f t) x y

def piece (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ :=
  twiceBank (compress (source f t)) true x

variable {f g : ℝ → ℝ → ℝ} {M N L : ℝ}

/-- The delayed support removes the Cauchy singularity even when x lies on
the formal Atlas cut. Absolute integrability holds before taking the angular
average. -/
theorem piece_integral (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7))
    (hx : x ∈ cell) (t : ℝ) :
    IntegrableOn (integrand f x t) (Ioi (144 / 7 : ℝ)) ∧
    piece f x t = ∫ y in Ioi (144 / 7 : ℝ), integrand f x t y := by
  have hrow : Density (compress (source f t)) chartOrder (4 * chartCost M) :=
    (h.global_tail (real_side true t)).density
  have hz (y : ℝ) (hy : 0 < y) (hy' : y ≤ 144 / 7) : source f t y = 0 :=
    h.regularRows.delayed hd y hy hy' true t (real_side _ _)
  have hx' : x < 144 / 7 := by linarith [show x ≤ 18 from hx.2]
  have ho := OffSpectrum.of_gap hz hx'
  have hi := hrow.integrable_of_offSpectrum ho
  refine ⟨hi.mono_set (Ioi_subset_Ioi (by norm_num)), ?_⟩
  rw [piece, hrow.agree_of_offSpectrum true ho, hrow.energy_of_offSpectrum ho]
  unfold integrand
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (by norm_num)) ?_
  intro y hy
  rw [energyIntegrand, hz y hy.1 (le_of_not_gt hy.2), mul_zero]

theorem integrand_eq (f : ℝ → ℝ → ℝ) (hy : 144 / 7 < y) (hx : x ∈ cell) (t : ℝ) :
    integrand f x t y =
      (((y ^ 3)⁻¹ : ℝ) : ℂ) * ((scaled y⁻¹ x : ℂ) * source f t y) := by
  have hy₀ : 0 < y := by linarith
  have hy' := Complex.ofReal_ne_zero.mpr hy₀.ne'
  have hxy : x < y := by linarith [show x ≤ 18 from hx.2]
  have hne : (y : ℂ) - x ≠ 0 := sub_ne_zero.mpr
    (fun h ↦ hxy.ne' (Complex.ofReal_injective h))
  have hh : 1 - y⁻¹ * x = (y - x) / y := by rw [inv_mul_eq_div, one_sub_div hy₀.ne']
  rw [integrand, energyIntegrand, scaled, hh]
  push_cast
  field_simp
  <;> ring

def major : ℝ := 6500 * (chartCost 1 + realChartCost 1)

def pieceCost : ℝ := major * lowTail

theorem major_nonneg : 0 ≤ major :=
  mul_nonneg (by norm_num) (add_nonneg (chartCost_nonneg zero_le_one) realChartCost_nonneg)

theorem pieceCost_nonneg : 0 ≤ pieceCost := mul_nonneg major_nonneg lowTail_nonneg

theorem source_size (h : Spatial f M) (hy : 1 ≤ y) (t : ℝ) :
    ‖source f t y‖ ≤ chartCost 1 * M * y ^ ((7 : ℝ) / 4) := by
  rw [← chartCost_mul, one_mul]
  exact h.global_size (real_side true t) hy

/-- The full 1/8 spatial exponent is available on a real chart even though
a smaller exponent is used to prove the unrestricted bank limits. -/
theorem source_dist (h : Spatial f M) (hy : 1 ≤ y) (ht : dist t t' ≤ δ) :
    dist (source f t y) (source f t' y) ≤
      realChartCost 1 * M * y ^ ((7 : ℝ) / 4) * δ ^ eighth := by
  have hM := h.nonneg
  have hC := realChartCost_nonneg
  have hy₀ := zero_lt_one.trans_le hy
  have he := h.real_chart_space hy true t t'
  rw [realChartCost_mul, ← Real.dist_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg ht (by norm_num [eighth])) (by positivity))

theorem integrand_size (h : Spatial f M) (hy : 144 / 7 < y) (hx : x ∈ cell) (t : ℝ) :
    ‖integrand f x t y‖ ≤ major * M * y ^ ((-5 : ℝ) / 4) := by
  have hy₁ : 1 ≤ y := by linarith
  have hy₀ := zero_lt_one.trans_le hy₁
  have hM := h.nonneg
  have hR := realChartCost_nonneg
  have hk : |scaled y⁻¹ x| ≤ 6500 := (scaled_size (inverse_mem hy) hx).trans (by norm_num)
  rw [integrand_eq f hy hx, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (y ^ 3)⁻¹), Real.norm_eq_abs, ← lowPower hy₀]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hk (source_size h hy₁ t) (norm_nonneg _) (by norm_num)) (by positivity)).trans ?_
  unfold major
  linarith only [show 0 ≤ (y ^ 3)⁻¹ * realChartCost 1 * M * y ^ ((7 : ℝ) / 4) by positivity]

theorem integrand_dist (h : Spatial f M) (hy : 144 / 7 < y)
    (hx : x ∈ cell) (hx' : x' ∈ cell) (hxx : dist x x' ≤ δ) (htt : dist t t' ≤ δ) :
    ‖integrand f x t y - integrand f x' t' y‖ ≤
      major * M * δ ^ eighth * y ^ ((-5 : ℝ) / 4) := by
  have hy₁ : 1 ≤ y := by linarith
  have hy₀ := zero_lt_one.trans_le hy₁
  have hδ : 0 ≤ δ := dist_nonneg.trans hxx
  have ha := inverse_mem hy
  have hk : |scaled y⁻¹ x| ≤ 6500 := (scaled_size ha hx).trans (by norm_num)
  have hd : |scaled y⁻¹ x - scaled y⁻¹ x'| ≤ 6500 * δ ^ eighth := by
    refine (scaled_holder ha hx hx').trans ?_
    rw [← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hxx (by norm_num [eighth])) (by norm_num)
  rw [integrand_eq f hy hx, integrand_eq f hy hx', ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (y ^ 3)⁻¹),
    ← dist_eq_norm, ← lowPower hy₀]
  refine (mul_le_mul_of_nonneg_left
    ((transfer_scale_dist _ _ _ _).trans (add_le_add
      (mul_le_mul hk (source_dist h hy₁ htt) dist_nonneg (by norm_num))
      (mul_le_mul hd (source_size h hy₁ t') (norm_nonneg _) (by positivity))))
    (by positivity)).trans_eq ?_
  unfold major
  ring

private theorem integral_bound {G : ℝ → ℂ} {C : ℝ}
    (h : ∀ y : ℝ, 144 / 7 < y → ‖G y‖ ≤ C * y ^ ((-5 : ℝ) / 4)) :
    ‖∫ y in Ioi (144 / 7 : ℝ), G y‖ ≤ C * lowTail := by
  have hi : Integrable (fun y : ℝ ↦ y ^ ((-5 : ℝ) / 4))
      (volume.restrict (Ioi (144 / 7 : ℝ))) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hb := norm_integral_le_of_norm_le (f := G) (hi.const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi h)
  rw [integral_const_mul] at hb
  exact hb

theorem piece_size (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7))
    (hx : x ∈ cell) (t : ℝ) : ‖piece f x t‖ ≤ pieceCost * M := by
  rw [(piece_integral h hd hx t).2]
  exact (integral_bound (G := integrand f x t)
    (fun _ hy ↦ integrand_size h hy hx t)).trans_eq (by unfold pieceCost; ring)

theorem piece_dist (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7))
    (hx : x ∈ cell) (hx' : x' ∈ cell) (hxx : dist x x' ≤ δ) (htt : dist t t' ≤ δ) :
    dist (piece f x t) (piece f x' t') ≤ pieceCost * M * δ ^ eighth := by
  obtain ⟨hi, he⟩ := piece_integral h hd hx t
  obtain ⟨hj, he'⟩ := piece_integral h hd hx' t'
  rw [dist_eq_norm, he, he', ← integral_sub hi hj]
  exact (integral_bound (G := fun y ↦ integrand f x t y - integrand f x' t' y)
    (fun _ hy ↦ integrand_dist h hy hx hx' hxx htt)).trans_eq (by unfold pieceCost; ring)

theorem piece_sub (h : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x ↦ f y x - g y x) L)
    (hd : DelayedRows (weighted f) (144 / 7)) (hd' : DelayedRows (weighted g) (144 / 7))
    (hx : x ∈ cell) (t : ℝ) :
    piece f x t - piece g x t = piece (fun y x ↦ f y x - g y x) x t := by
  obtain ⟨hi, he⟩ := piece_integral h hd hx t
  obtain ⟨hj, he'⟩ := piece_integral hg hd' hx t
  rw [he, he', (piece_integral hΔ (delayed_sub hd hd') hx t).2, ← integral_sub hi hj]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  simp only [integrand, energyIntegrand, source, ← mul_sub,
    h.chart_sub hg hΔ (by linarith [mem_Ioi.mp hy] : 1 ≤ y)]

/-! ## The six orientations with both transfer coordinates moving -/

def orderedSum (f : ℝ → ℝ → ℝ) (s t u : ℝ) : ℂ :=
  piece f s t + piece f s u + piece f t s + piece f t u + piece f u s + piece f u t

def sample (B : Bank → Point → ℂ) (s : WindowBand) (z : ℝ) : ℂ :=
  upperTrace B s.val (Rate.transfer s.val z)

/-- All variables are real in this chart. Each pair is on the two true lips,
as required by the definition of upperTrace. -/
theorem sample_eq (f : ℝ → ℝ → ℝ) (s : WindowBand) (z : ℝ) :
    sample (filteredBanks (weighted f)) s z =
      (π : ℂ)⁻¹ * orderedSum f s.val (Rate.transfer s.val z) (Rate.transfer s.val (-z)) := by
  have he : (4 : ℂ) - s.val - Rate.transfer s.val z =
      (Rate.transfer s.val (-z) : ℂ) := by
    unfold Rate.transfer
    push_cast
    ring
  simp only [sample, upperTrace, filteredBanks, reconstructedBanks, Pi.smul_apply,
    Complex.real_smul, Complex.ofReal_inv, sixBanks, pairCoordinates, coordinate, he, pairBank_real]
  <;> rfl

private theorem six_dist {a b c d e f a' b' c' d' e' f' : ℂ} {R : ℝ}
    (ha : dist a a' ≤ R) (hb : dist b b' ≤ R) (hc : dist c c' ≤ R)
    (hd : dist d d' ≤ R) (he : dist e e' ≤ R) (hf : dist f f' ≤ R) :
    dist (a + b + c + d + e + f) (a' + b' + c' + d' + e' + f') ≤ 6 * R := by
  have h₂ := (dist_add_add_le _ _ _ _).trans (add_le_add ha hb)
  have h₃ := (dist_add_add_le _ _ _ _).trans (add_le_add h₂ hc)
  have h₄ := (dist_add_add_le _ _ _ _).trans (add_le_add h₃ hd)
  have h₅ := (dist_add_add_le _ _ _ _).trans (add_le_add h₄ he)
  exact ((dist_add_add_le _ _ _ _).trans (add_le_add h₅ hf)).trans_eq (by ring)

private theorem six_norm {a b c d e f : ℂ} {R : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R)
    (hd : ‖d‖ ≤ R) (he : ‖e‖ ≤ R) (hf : ‖f‖ ≤ R) :
    ‖a + b + c + d + e + f‖ ≤ 6 * R := by
  rw [← dist_zero_right] at ha hb hc hd he hf
  simpa using six_dist ha hb hc hd he hf

private theorem energy_mem (s : WindowBand) : s.val ∈ cell := by
  have hs : s.val ∈ Icc (4 : ℝ) (35 / 2) := s.property
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem transfer_mem (s : WindowBand) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Rate.transfer s.val z ∈ cell := by
  have hs : s.val ∈ Icc (4 : ℝ) (35 / 2) := s.property
  unfold Rate.transfer
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hz.1), hs.2]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.1])
      (sub_nonpos.mpr hz.2)).trans (by norm_num)

private theorem neg_mem {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : -z ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- The factor 1/4 of the angular integral gives 1/2 separately in the
supremum and Hölder bounds. Their sum is the constant below. -/
def cost : ℝ := ‖(π : ℂ)⁻¹‖ * 6 * pieceCost

theorem cost_nonneg : 0 ≤ cost :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (by norm_num)) pieceCost_nonneg

theorem sample_size (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7))
    (s : WindowBand) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ‖sample (filteredBanks (weighted f)) s z‖ ≤ cost * M := by
  have hs := piece_size h hd (energy_mem s)
  have ht := piece_size h hd (transfer_mem s hz)
  have hu := piece_size h hd (transfer_mem s (neg_mem hz))
  rw [sample_eq, norm_mul, orderedSum]
  refine (mul_le_mul_of_nonneg_left (six_norm (hs _) (hs _) (ht _) (ht _) (hu _) (hu _))
    (norm_nonneg _)).trans_eq ?_
  unfold cost
  ring

theorem sample_dist (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7))
    (s s' : WindowBand) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    dist (sample (filteredBanks (weighted f)) s z)
      (sample (filteredBanks (weighted f)) s' z) ≤ cost * M * dist s s' ^ eighth := by
  have h₁ : dist s.val s'.val ≤ dist s s' := le_rfl
  have h₂ : dist (Rate.transfer s.val z) (Rate.transfer s'.val z) ≤ dist s s' :=
    Scalar.Window.angle_dist hz _ _
  have h₃ : dist (Rate.transfer s.val (-z)) (Rate.transfer s'.val (-z)) ≤ dist s s' :=
    Scalar.Window.angle_dist (neg_mem hz) _ _
  have hs := energy_mem s
  have hs' := energy_mem s'
  have ht := transfer_mem s hz
  have ht' := transfer_mem s' hz
  have hu := transfer_mem s (neg_mem hz)
  have hu' := transfer_mem s' (neg_mem hz)
  rw [sample_eq, sample_eq, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm,
    orderedSum, orderedSum]
  refine (mul_le_mul_of_nonneg_left
    (six_dist
      (piece_dist h hd hs hs' h₁ h₂) (piece_dist h hd hs hs' h₁ h₃)
      (piece_dist h hd ht ht' h₂ h₁) (piece_dist h hd ht ht' h₂ h₃)
      (piece_dist h hd hu hu' h₃ h₁) (piece_dist h hd hu hu' h₃ h₂))
    (norm_nonneg _)).trans_eq ?_
  unfold cost
  ring

theorem sample_sub (h : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x ↦ f y x - g y x) L)
    (hd : DelayedRows (weighted f) (144 / 7)) (hd' : DelayedRows (weighted g) (144 / 7))
    (s : WindowBand) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    sample (filteredBanks (weighted f)) s z - sample (filteredBanks (weighted g)) s z =
      sample (filteredBanks (weighted (fun y x ↦ f y x - g y x))) s z := by
  have hs := piece_sub h hg hΔ hd hd' (energy_mem s)
  have ht := piece_sub h hg hΔ hd hd' (transfer_mem s hz)
  have hu := piece_sub h hg hΔ hd hd' (transfer_mem s (neg_mem hz))
  simp only [sample_eq, orderedSum, ← hs, ← ht, ← hu]
  ring

/-! ## A total angular projection into the prescribed 1/8 space -/

variable {A : Point → ℂ} {B : Bank → Point → ℂ} {R : ℝ}

/-- A bound at the very same angular coordinate. No estimate for an arbitrary
pullback of a rectangular Hölder norm is used. -/
structure AngularBound (B : Bank → Point → ℂ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  size : ∀ s : WindowBand, ∀ z ∈ Icc (-1 : ℝ) 1, ‖sample B s z‖ ≤ R
  holder : ∀ s s' : WindowBand, ∀ z ∈ Icc (-1 : ℝ) 1,
    dist (sample B s z) (sample B s' z) ≤ R * dist s s' ^ standard.μ.val

theorem angular (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7)) :
    AngularBound (filteredBanks (weighted f)) (cost * M) :=
  ⟨mul_nonneg cost_nonneg h.nonneg, fun s _ hz ↦ sample_size h hd s hz,
    fun s s' _ hz ↦ sample_dist h hd s s' hz⟩

theorem sample_integrable (h : HasBankValues A B) (s : WindowBand) :
    IntervalIntegrable (sample B s) volume (-1) 1 :=
  ((continuous_upperTrace h s.property.1).comp (show Continuous (Rate.transfer s.val) by
    unfold Rate.transfer; fun_prop)).intervalIntegrable _ _

def coefficient (B : Bank → Point → ℂ) (s : WindowBand) : ℝ :=
  (∫ z in (-1 : ℝ)..1, sample B s z).re / 4

theorem coefficient_wave (B : Bank → Point → ℂ) (s : WindowBand) :
    (partialWave B 0 s.val).re = speed s.val * coefficient B s := by
  rw [partialWave_rescale _ _ s.property.1, speed_of_ge s.property.1]
  simp only [legendre_zero, Complex.ofReal_one, mul_one, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  unfold coefficient sample Rate.transfer
  ring

theorem coefficient_threshold (B : Bank → Point → ℂ) :
    coefficient B ⟨4, le_rfl, standard.hH⟩ = (upperTrace B 4 0).re / 2 := by
  have he : sample B ⟨4, le_rfl, standard.hH⟩ = fun _ ↦ upperTrace B 4 0 := by
    funext z
    change upperTrace B 4 ((4 - 4) / 2 * (z - 1)) = _
    rw [sub_self, zero_div, zero_mul]
  rw [coefficient, he, intervalIntegral.integral_const, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem AngularBound.coefficient_size (h : AngularBound B R) (s : WindowBand) :
    ‖coefficient B s‖ ≤ R / 2 := by
  have hi : ‖∫ z in (-1 : ℝ)..1, sample B s z‖ ≤ R * |(1 : ℝ) - -1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    exact h.size s z ⟨hz.1.le, hz.2⟩
  norm_num at hi
  rw [coefficient, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith only [(Complex.abs_re_le_norm _).trans hi]

theorem AngularBound.coefficient_dist (h : AngularBound B R) (hb : HasBankValues A B)
    (s t : WindowBand) :
    dist (coefficient B s) (coefficient B t) ≤ R / 2 * dist s t ^ standard.μ.val := by
  have hi : ‖∫ z in (-1 : ℝ)..1, sample B s z - sample B t z‖ ≤
      R * dist s t ^ standard.μ.val * |(1 : ℝ) - -1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    rw [← dist_eq_norm]
    exact h.holder s t z ⟨hz.1.le, hz.2⟩
  rw [intervalIntegral.integral_sub (sample_integrable hb s) (sample_integrable hb t)] at hi
  norm_num at hi
  rw [Real.dist_eq, coefficient, coefficient, ← sub_div, ← Complex.sub_re, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith only [(Complex.abs_re_le_norm _).trans hi]

/-- The output exists independently of any chosen upper bound. Select the
unique function with the angular coefficients, and use zero outside the
domain on which such a function exists. -/
def project (B : Bank → Point → ℂ) : standard.Data := by
  classical
  exact if h : ∃ b : standard.Data, ∀ s : WindowBand, value b s = coefficient B s
    then h.choose else 0

theorem AngularBound.pack (h : AngularBound B R) (hb : HasBankValues A B) :
    (∀ s : WindowBand, value (project B) s = coefficient B s) ∧ ‖project B‖ ≤ R := by
  classical
  have h₀ := div_nonneg h.nonneg (by norm_num : (0 : ℝ) ≤ 2)
  let u := ofBounds standard.μ (coefficient B) h₀ h.coefficient_size (h.coefficient_dist hb)
  have hw : ∃ b : standard.Data, ∀ s : WindowBand, value b s = coefficient B s :=
    ⟨u, fun _ ↦ rfl⟩
  have he (s : WindowBand) : value (project B) s = coefficient B s := by
    unfold project
    rw [dif_pos hw]
    exact hw.choose_spec s
  have hu : project B = u := by
    apply PaperLib.LipschitzSum.ext
    intro x
    exact he x.val
  refine ⟨he, ?_⟩
  rw [hu]
  exact (norm_ofBounds_le _ _ h₀ h₀ h.coefficient_size (h.coefficient_dist hb)).trans_eq (by ring)

theorem AngularBound.wave (h : AngularBound B R) (hb : HasBankValues A B) (s : WindowBand) :
    (partialWave B 0 s.val).re = speed s.val * value (project B) s := by
  rw [(h.pack hb).1 s, coefficient_wave]

/-- The trial datum depends only on f, including at s = 4 where speed vanishes. -/
def b (f : ℝ → ℝ → ℝ) : standard.Data := project (filteredBanks (weighted f))

theorem b_value (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7))
    (s : WindowBand) :
    value (b f) s = coefficient (filteredBanks (weighted f)) s :=
  ((angular h hd).pack h.analytic.boundary).1 s

theorem b_threshold (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7)) :
    value (b f) ⟨4, le_rfl, standard.hH⟩ =
      (upperTrace (filteredBanks (weighted f)) 4 0).re / 2 :=
  (b_value h hd _).trans (coefficient_threshold _)

theorem norm_le (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7)) :
    ‖b f‖ ≤ cost * M :=
  ((angular h hd).pack h.analytic.boundary).2

theorem wave_re (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7))
    (s : WindowBand) :
    (partialWave (filteredBanks (weighted f)) 0 s.val).re = speed s.val * value (b f) s :=
  (angular h hd).wave h.analytic.boundary s

theorem exists_profile (h : Spatial f M) (hd : DelayedRows (weighted f) (144 / 7)) :
    ∃ u : standard.Data, ‖u‖ ≤ cost * M ∧ ∀ s : WindowBand,
      (partialWave (filteredBanks (weighted f)) 0 s.val).re = speed s.val * value u s :=
  ⟨b f, norm_le h hd, wave_re h hd⟩

/-- The difference is taken before averaging, including at threshold. Equality
of the two unnormalized partial waves alone would not determine that value. -/
theorem b_sub (h : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x ↦ f y x - g y x) L)
    (hd : DelayedRows (weighted f) (144 / 7)) (hd' : DelayedRows (weighted g) (144 / 7)) :
    b f - b g = b (fun y x ↦ f y x - g y x) := by
  apply PaperLib.LipschitzSum.ext
  intro x
  let s : WindowBand := x.val
  change value (b f) s - value (b g) s = value (b (fun y x ↦ f y x - g y x)) s
  have he : (∫ z in (-1 : ℝ)..1, sample (filteredBanks (weighted f)) s z) -
      (∫ z in (-1 : ℝ)..1, sample (filteredBanks (weighted g)) s z) =
      ∫ z in (-1 : ℝ)..1, sample (filteredBanks (weighted (fun y x ↦ f y x - g y x))) s z := by
    rw [← intervalIntegral.integral_sub (sample_integrable h.analytic.boundary s)
      (sample_integrable hg.analytic.boundary s)]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    exact sample_sub h hg hΔ hd hd' s hz
  unfold b
  rw [((angular h hd).pack h.analytic.boundary).1 s,
    ((angular hg hd').pack hg.analytic.boundary).1 s,
    ((angular hΔ (delayed_sub hd hd')).pack hΔ.analytic.boundary).1 s]
  unfold coefficient
  rw [← sub_div, ← Complex.sub_re, he]

theorem sub_norm_le (h : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x ↦ f y x - g y x) L)
    (hd : DelayedRows (weighted f) (144 / 7)) (hd' : DelayedRows (weighted g) (144 / 7)) :
    ‖b f - b g‖ ≤ cost * L := by
  rw [b_sub h hg hΔ hd hd']
  exact norm_le hΔ (delayed_sub hd hd')

theorem wave_sub (h : Spatial f M) (hg : Spatial g N)
    (hd : DelayedRows (weighted f) (144 / 7)) (hd' : DelayedRows (weighted g) (144 / 7))
    (s : WindowBand) :
    (partialWave (filteredBanks (weighted f) - filteredBanks (weighted g)) 0 s.val).re =
      speed s.val * value (b f - b g) s := by
  rw [show filteredBanks (weighted f) - filteredBanks (weighted g) =
      (-1 : ℝ) • filteredBanks (weighted g) + filteredBanks (weighted f) by
        rw [neg_one_smul, add_comm, sub_eq_add_neg],
    partialWave_scale_add hg.analytic.boundary h.analytic.boundary _ _ s.property.1,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, add_comm, ← sub_eq_add_neg,
    Complex.sub_re, wave_re h hd, wave_re hg hd', ← mul_sub]
  rfl

end Froissart.TrialReal
