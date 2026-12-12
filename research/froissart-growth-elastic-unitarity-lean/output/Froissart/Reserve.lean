module

public import Froissart.Rebuild
public import Froissart.BoundaryFloor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold reserve by a pointwise comparison of the two physical kernels

For x >= 0 the paired, twice-subtracted kernels at x and 4-s-x dominate
their paired value at any physical transfer. The scalar channel contributes
the same amount at both arguments, with either sign allowed. This yields
the compact light floor directly from the threshold S wave, without a
partial-wave series continuation argument.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {x y t s p : ℝ} {A : Point → ℂ} {B : Trace}

namespace Reconstruction

theorem realKernel_pair {u v : ℝ} (hy : 0 < y) (hu : u < y) (hv : v < y) :
    realKernel y u + realKernel y v =
    (2*y-(u+v)) / ((y-u)*(y-v)) - 2/y - (u+v)/y^2 := by
  have h₁ := sub_pos.mpr hu
  have h₂ := sub_pos.mpr hv
  unfold realKernel
  field_simp
  ring

theorem realKernel_physical_le (hs : 4 ≤ s) (hy : 0 < y)
    (hx : 0 ≤ x) (hx' : x < y) (ht : t ∈ Icc (4-s) 0) :
    realKernel y t + realKernel y (4-s-t) ≤ realKernel y x + realKernel y (4-x-s) := by
  have ht' : 4-s-t ≤ 0 := by linarith [ht.1]
  have hu : 4-x-s < y := by linarith
  rw [realKernel_pair hy (ht.2.trans_lt hy) (ht'.trans_lt hy), realKernel_pair hy hx' hu,
    show t + (4-s-t) = 4-s by ring, show x+(4-x-s) = 4-s by ring]
  have h₁ : 0 ≤ 2*y-(4-s) := by linarith
  have h₂ : 0 < (y-x)*(y-(4-x-s)) := mul_pos (sub_pos.mpr hx') (sub_pos.mpr hu)
  refine sub_le_sub (sub_le_sub (div_le_div_of_nonneg_left h₁ h₂ ?_) le_rfl) le_rfl
  nlinarith [mul_nonneg_of_nonpos_of_nonpos ht.2 ht',
    mul_nonpos_of_nonneg_of_nonpos hx (by linarith : 4-x-s ≤ 0)]

end Reconstruction

theorem sWave_im_upper (h : HasBankValues A B) (hs : 4 < s) {c : ℝ}
    (hc : ∀ t ∈ Icc (4-s) 0, (upperTrace B s t).im ≤ c) :
    2 / √((s-4)/s) * (partialWave B 0 s).im ≤ c := by
  have hs₀ : 0 < s := by linarith
  have hd := sub_pos.mpr hs
  have hv : 0 < √((s-4)/s) := by positivity
  let f := fun z : ℝ => upperTrace B s ((s-4)/2*(z-1))
  have hf : Continuous f := (continuous_upperTrace h hs.le).comp
    (show Continuous (fun z : ℝ => (s-4)/2*(z-1)) by fun_prop)
  have hi : (∫ z in (-1:ℝ)..1, (f z).im) ≤ ∫ _ in (-1:ℝ)..1, c := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((Complex.continuous_im.comp hf).intervalIntegrable _ _) intervalIntegrable_const ?_
    intro z hz
    apply hc
    exact ⟨by nlinarith [mul_nonneg hd.le (show 0 ≤ z+1 by linarith [hz.1])],
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz.2)⟩
  have he : (∫ z in (-1:ℝ)..1, (f z).im) = (∫ z in (-1:ℝ)..1, f z).im :=
    intervalIntegral.intervalIntegral_im (hf.intervalIntegrable _ _)
  rw [he, intervalIntegral.integral_const, smul_eq_mul] at hi
  have h₀ (z : ℝ) : legendre 0 z = 1 := by simp [legendre, Polynomial.shiftedLegendre]
  rw [partialWave_rescale _ _ hs.le]
  simp_rw [h₀, Complex.ofReal_one, mul_one]
  change 2 / √((s-4)/s) * (↑(√((s-4)/s)/4) * ∫ z in (-1:ℝ)..1, f z : ℂ).im ≤ c
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,← mul_assoc]
  rw [show 2 / √((s-4)/s) * (√((s-4)/s)/4) = 1/2 by field_simp; norm_num]
  linarith

namespace Model

open Scalar.Window
open Reconstruction (realKernel energyIntegrand)

variable {ρ : ℝ → ℝ → ℝ} {μ C ε : ℝ}

theorem Input.integrable_term (h : Input ρ μ C) (hs : s ∈ Icc (4:ℝ) 18)
    (hx : x < 144/7) :
    IntegrableOn (fun y => ρ y s * realKernel y x) (Ioi (144/7:ℝ)) := by
  let G := Rate.filteredChart ρ
  have hg := h.regular.delayed h.delayed
  have hd := h.family.transfer_density s
  have hoff := Reconstruction.OffSpectrum.of_gap
    (f := Reconstruction.transferJump G s) (fun _ hy hy' => hg.transfer_zero hy hy' s) hx
  have hi := (hd.integrable_of_offSpectrum hoff).mono_set
    (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 144/7))
  have hfi : Integrable (energyIntegrand (Reconstruction.transferJump G s) x)
      (volume.restrict (Ioi (144/7:ℝ))) := hi
  refine (hfi.im.div_const (2:ℝ)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change (energyIntegrand (Reconstruction.transferJump (Rate.filteredChart ρ) s) x y).im / 2 = _
  have hy' : 0 < y := by linarith [mem_Ioi.mp hy]
  rw [energyIntegrand,h.regular.light_jump hy' hs,← Complex.ofReal_sub,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.I_re, Complex.I_im, realKernel]
  ring

theorem Input.integrable_pair (h : Input ρ μ C) (hs : s ∈ Icc (4:ℝ) 18)
    {u v : ℝ} (hu : u < 144/7) (hv : v < 144/7) :
    IntegrableOn (fun y => ρ y s * (realKernel y u + realKernel y v)) (Ioi (144/7:ℝ)) := by
  simp_rw [mul_add]
  exact (h.integrable_term hs hu).add (h.integrable_term hs hv)

theorem Input.compare (h : Input ρ μ C) (hs : s ∈ Icc (4:ℝ) 18)
    (hx : x ∈ Icc (0:ℝ) 17) (ht : t ∈ Icc (4-s) 0) :
    (upperTrace (Rate.filteredBanks ρ) s t).im ≤ (transferJump (Rate.filteredBanks ρ) x s).re := by
  have hs₀ : 0 < s := by linarith [hs.1]
  have hsY : s ≤ 144/7 := by linarith [hs.2]
  have hxY : x < 144/7 := by linarith [hx.2]
  have huY : 4-x-s < 144/7 := by linarith [hx.1]
  have he := h.family.compact_feedback (h.regular.delayed h.delayed)
    (by norm_num) hs₀ hsY hxY huY true false (fun y => ρ y s)
    (fun _ hy => h.regular.light_jump (by linarith) hs)
  rw [h.regular.compact_absorption h.family h.delayed hs hsY ht,transferJump,
    show tJump (Rate.filteredBanks ρ) true false (x,s) = _ from he,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero),Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    (h.integrable_pair hs (by linarith [ht.2] : t < 144/7)
      (by linarith [ht.1] : 4-s-t < 144/7))
    (h.integrable_pair hs hxY huY) ?_) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' := mem_Ioi.mp hy
  exact mul_le_mul_of_nonneg_left
    (Reconstruction.realKernel_physical_le hs.1 (by linarith) hx.1 (hxY.trans hy') ht)
    (h.positive y (by linarith) s hs)

theorem scalar_jump (Z : standard.Data) (hs : 4 ≤ s) (ht : t ∈ Icc (4-s) 0) (x : ℝ) :
    transferJump (standard.trace Z) x s = (↑(upperTrace (standard.trace Z) s t).im : ℂ) := by
  have h := standard.amplitude_spec Z (le_refl 0)
  have he := Reconstruction.physical_tJump h.toAnalyticBlock (fun _ hp => (h.crossing _ hp).1)
    hs ht true false
  have hx : tJump (standard.trace Z) true false (x,s) =
      tJump (standard.trace Z) true false (t,s) := by
    simp only [Scalar.Window.trace,tJump,channelBanks,bankSigns,coordinate]
    ring
  rw [transferJump,hx,he,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

theorem Input.compare_lift (h : Input ρ μ C) (Z : standard.Data)
    (hs : s ∈ Icc (4:ℝ) 18) (hx : x ∈ Icc (0:ℝ) 17) (ht : t ∈ Icc (4-s) 0) :
    (upperTrace (trace ρ Z) s t).im ≤ (transferJump (trace ρ Z) x s).re := by
  have he (U V : Trace) : transferJump (U+V) x s = transferJump U x s + transferJump V x s := by
    simp only [transferJump,tJump,Pi.add_apply]
    ring
  rw [trace,he,scalar_jump Z hs.1 ht]
  change (upperTrace (Rate.filteredBanks ρ) s t + upperTrace (standard.trace Z) s t).im ≤ _
  rw [Complex.add_im,Complex.add_re,Complex.ofReal_re]
  exact add_le_add_left (h.compare hs hx ht) _

/-- Only a nonnegative seed jump is used on the threshold square. -/
theorem Input.threshold (h : Input ρ μ C) (Z : standard.Data) (ha : Amplitude p A B)
    (hs : s ∈ Ioc (4:ℝ) 5) (he : 0 ≤ ε)
    (hx : x ∈ Icc (0:ℝ) 17) (hjump : 0 ≤ (transferJump B x s).re)
    (hzero : (partialWave B 0 s).im = 0) :
    2 / √((s-4)/s) * (partialWave (ε • B + trace ρ Z) 0 s).im ≤
      (transferJump (ε • B + trace ρ Z) x s).re := by
  have hcor := (h.amplitude Z).boundary
  rw [partialWave_scale_add ha.boundary hcor ε 0 hs.1.le,
    transferJump_scale_add,Complex.add_im,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,
    hzero,mul_zero,zero_add,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact le_trans (sWave_im_upper hcor hs.1
    (fun _ ht => h.compare_lift Z ⟨hs.1.le,by linarith [hs.2]⟩ hx ht))
    (le_add_of_nonneg_left (mul_nonneg he hjump))

end Model

end Froissart
