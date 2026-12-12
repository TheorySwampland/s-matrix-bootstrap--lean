module

public import Froissart.RatePhaseWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed bound for the deweighted bank and a strictly positive reserve

The reserve is supported above 17.5 and only the plateau [283/16, 285/16]
is used in the lower bound. It is sized once for the ball, before choosing
any density. The estimate includes the core endpoint 17.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Froissart.Cauchy
open scoped Interval

namespace Froissart.Rate

def response (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  bank (light g) true t + (extraIntegral g n t : ℂ)

def responseCost : ℝ := factor eighth / 2 + 14 + 14 * extraCost

def bufferSize (K D : ℝ) : ℝ :=
  112 * (responseCost * (9 * phaseCap * baseCost K) + π * D * phaseCap)

/-- The nonnegative real sector may be used even for signed auxiliary rows. -/
def Sector (D : ℝ) (z : ℂ) : Prop := D * |z.im| ≤ z.re

variable {q : ℝ → ℝ → ℝ} {g h : ℝ → ℝ} {x y t δ a K C D E M : ℝ}

theorem responseCost_pos : 0 < responseCost := by
  have h := factor_nonneg eighth
  have he := extraCost_pos
  unfold responseCost
  positivity

theorem bufferSize_nonneg (hK : MaskBound K) (hD : 0 ≤ D) : 0 ≤ bufferSize K D := by
  have h := responseCost_pos
  have hc := phaseCap_pos
  have hb := hK.baseCost_nonneg
  unfold bufferSize
  positivity

theorem Slice.bank_size (hg : Slice g C) (e : Bool) (z : ℂ) :
    ‖bank (light g) e z‖ ≤ (factor eighth / 2 + 14) * C := by
  have hL : (∫ x, ‖light g x‖) ≤ C * 14 := by
    have he : (∫ x in Icc (4 : ℝ) 18, ‖light g x‖) = ∫ x, ‖light g x‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [light, hx])
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := C)
      (f := fun x => ‖light g x‖) (s := Icc (4 : ℝ) 18) isCompact_Icc.measure_lt_top
      (fun x hx => by
        rw [Real.norm_of_nonneg (norm_nonneg _), light, indicator_of_mem hx,
          Complex.norm_real, Real.norm_eq_abs]
        exact hg.size _ hx)
    rw [he, Real.norm_eq_abs, Real.volume_real_Icc_of_le (by norm_num),
      show (18 : ℝ) - 4 = 14 by norm_num] at hi
    exact (le_abs_self _).trans hi
  apply (hg.regular.bank_bound e z).trans
  linarith

theorem Slice.response_bound (hg : Slice g C) (ht : t ≤ 18) (n : ℕ) :
    ‖response g n t‖ ≤ responseCost * C := by
  unfold response
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add (hg.bank_size _ _) (extraIntegral_le ht hg n)).trans_eq
    (by unfold responseCost; ring)

theorem light_real (g : ℝ → ℝ) (x : ℝ) : star (light g x) = light g x := by
  by_cases hx : x ∈ Icc (4 : ℝ) 18 <;> simp [light,hx]

theorem Slice.response_im (hg : Slice g C) (ht : t ∈ Icc (4:ℝ) 17) (n : ℕ) :
    (response g n t).im = π * g t := by
  have ht' : t ∈ Icc (4:ℝ) 18 := ⟨ht.1, by linarith [ht.2]⟩
  rw [response, Complex.add_im, Complex.ofReal_im, add_zero, hg.regular.bank_im (light_real g),
    light, indicator_of_mem ht', Complex.ofReal_re]

theorem response_linear (hg : Slice g C) (hh : Slice h E) (a : ℝ) (ht : t ≤ 18) (n : ℕ) :
    response (fun x => g x + a * h x) n t = response g n t + (a:ℂ) * response h n t := by
  have he : light (fun x => g x + a * h x) = light g + a • light h := by
    funext x
    by_cases hx : x ∈ Icc (4:ℝ) 18 <;> simp [light,hx,Complex.real_smul]
  have hc := phaseExtra_continuous ht n
  have h₁ : IntervalIntegrable (fun x => g x * phaseExtra n t x) volume 4 18 :=
    (hg.continuous.mul hc).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable (fun x => a * (h x * phaseExtra n t x)) volume 4 18 :=
    (continuousOn_const.mul (hh.continuous.mul hc)).intervalIntegrable_of_Icc (by norm_num)
  have hx : extraIntegral (fun x => g x + a * h x) n t =
      extraIntegral g n t + a * extraIntegral h n t := by
    unfold extraIntegral
    simp only [add_mul, mul_assoc]
    rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul]
  unfold response
  rw [he, hx, hg.regular.bank_add (hh.regular.smul a), hh.regular.bank_smul, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem filler_zero (δ : ℝ) (hx : x ≤ 282/16) : filler δ x = 0 := by
  rw [filler, bump_left hx, mul_zero]

theorem filler_nonneg (δ x : ℝ) : 0 ≤ filler δ x :=
  mul_nonneg (Real.rpow_nonneg (inv_pos.mpr (r_pos x)).le δ) (bump_mem x).1

theorem filler_bank (hK : MaskBound K) (hδ : δ ∈ Icc (4:ℝ) 8)
    (ht : t ≤ 17) :
    bank (light (filler δ)) true t =
      ((∫ x in (282/16:ℝ)..18, filler δ x / (x-t) : ℝ) : ℂ) := by
  have hs : tsupport (light (filler δ)) ⊆ Ici (282/16:ℝ) := by
    apply closure_minimal _ isClosed_Ici
    intro x hx
    change 282/16 ≤ x
    by_contra h
    have h' : x ≤ 282/16 := le_of_not_ge h
    exact hx (by
      by_cases hu : x ∈ Icc (4:ℝ) 18 <;> simp [light,hu,filler_zero δ h'])
  have ho : (t:ℂ) ∉ ((↑) : ℝ → ℂ) '' tsupport (light (filler δ)) := by
    rintro ⟨x,hx,he⟩
    have hx' : 282/16 ≤ x := hs hx
    linarith [Complex.ofReal_injective he]
  have hh := hK.filler_slice hδ
  rw [bank_off hh.regular.integral (light_compact _) _ ho, transform_light,
    ← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le (by norm_num : (4:ℝ) ≤ 18),
    intervalIntegral.integral_of_le (by norm_num : (282:ℝ)/16 ≤ 18)]
  simp only [div_eq_mul_inv, kernel, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc (by norm_num : (4:ℝ) ≤ 282/16) le_rfl) ?_
  intro x hx
  have hle : x ≤ 282/16 := le_of_not_gt fun h => hx.2 ⟨h,hx.1.2⟩
  rw [filler_zero δ hle, Complex.ofReal_zero, zero_mul]

theorem filler_response (hK : MaskBound K) (hδ : δ ∈ Icc (4:ℝ) 8)
    (ht : t ∈ Icc (4:ℝ) 17) (n : ℕ) :
    1 / 112 ≤ (response (filler δ) n t).re := by
  let F := fun x => filler δ x / (x-t)
  have hh := hK.filler_slice hδ
  have hc : ContinuousOn F (Icc (282/16:ℝ) 18) :=
    (hh.continuous.mono (Icc_subset_Icc (by norm_num) le_rfl)).div
      ((continuousOn_id' _).sub continuousOn_const) (fun x hx => by linarith [ht.2,hx.1])
  have hi : IntervalIntegrable F volume (282/16) 18 := hc.intervalIntegrable_of_Icc (by norm_num)
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (282/16:ℝ) 18)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (filler_nonneg _ _) (by linarith [ht.2,hx.1])
  have hb : (∫ _ in (283/16:ℝ)..(285/16), (1:ℝ)/14) ≤
      ∫ x in (283/16:ℝ)..(285/16), F x := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((hc.mono (Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc (by norm_num))
    intro x hx
    have hx' : x ∈ Icc (4:ℝ) 18 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    unfold F
    rw [filler, bump_plateau hx, mul_one]
    have hh' := phaseWeight_mem hδ hx'
    exact div_le_div₀ (zero_le_one.trans hh'.1) hh'.1 (by linarith [ht.2,hx.1])
      (by linarith [ht.1,hx.2])
  have he := hb.trans (intervalIntegral.integral_mono_interval (by norm_num)
    (by norm_num) (by norm_num) hp hi)
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  rw [response, Complex.add_re, filler_bank hK hδ ht.2, Complex.ofReal_re, Complex.ofReal_re]
  apply le_trans _ (le_add_of_nonneg_right (extraIntegral_nonneg (ht.2.trans (by norm_num : (17:ℝ) ≤ 18))
    (fun x _ => filler_nonneg δ x) n))
  exact le_trans (le_of_eq (by norm_num)) he

/-- Independent of the signs of the auxiliary density. Only the added
positive buffer is used for the lower bound. -/
theorem Auxiliary.response_sector (h : Auxiliary q M) (hK : MaskBound K)
    (hD : 0 ≤ D) (hy : 4 ≤ y) (hδ : δ ∈ Icc (4:ℝ) 8)
    (ht : t ∈ Icc (4:ℝ) 17) (n : ℕ) :
    Sector D (response (phaseData q M (bufferSize K D) y δ) n t) := by
  let Λ := bufferSize K D
  have hΛ : 0 ≤ Λ := bufferSize_nonneg hK hD
  have hM := h.nonneg
  have h₁ := h.unbuffered_slice hK hy hδ
  have h₂ := hK.filler_slice hδ
  have hg := h.phaseData_slice hK hy hΛ hδ
  have hcost : -(responseCost * (9 * phaseCap * (baseCost K * M))) ≤
      (response (unbuffered q M y δ) n t).re :=
    (neg_le_neg (h₁.response_bound (ht.2.trans (by norm_num : (17:ℝ) ≤ 18)) n)).trans
      (abs_le.mp (Complex.abs_re_le_norm _)).1
  have he : response (phaseData q M Λ y δ) n t =
      response (unbuffered q M y δ) n t + ((Λ * M:ℝ):ℂ) * response (filler δ) n t :=
    response_linear h₁ h₂ _ (ht.2.trans (by norm_num)) n
  have hfloor := mul_le_mul_of_nonneg_left (filler_response hK hδ ht n) (mul_nonneg hΛ hM)
  change D * |(response (phaseData q M Λ y δ) n t).im| ≤ _
  rw [hg.response_im ht n, abs_mul, abs_of_pos Real.pi_pos]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.phaseData_core hy ht hδ Λ) pi_pos.le) hD)
  change _ ≤ (response (phaseData q M Λ y δ) n t).re
  rw [he, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply le_trans _ (add_le_add hcost hfloor)
  unfold Λ bufferSize
  exact le_of_eq (by ring)

end Froissart.Rate
