module

public import Froissart.Inversion
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed discontinuity separated from the light band

The estimate is used before the first energy row is active. The doubly
subtracted inversion retains two powers for integrability and uses all
remaining powers of the Heine denominator for exponential decay.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {s t p C : ℝ} {n : ℕ} {A : Point → ℂ} {B : Trace}

theorem weightQ_strip (hs : 4 < s) (ht : 18 ≤ t) (k : ℕ) :
    weightQ s (k+2) t ≤ exp (-(k:ℝ) * Rate.α s 18) * weightQ s 2 t := by
  have hd := sub_pos.mpr hs
  have ha := angle_gt hs (by linarith : 0 < t)
  have hb := angle_gt hs (by norm_num : (0:ℝ) < 18)
  have hab : angle s 18 ≤ angle s t := by unfold angle; gcongr
  have hα : Rate.α s 18 ≤ arcosh (angle s t) :=
    (arcosh_le_arcosh (zero_lt_one.trans hb) (zero_lt_one.trans ha)).mpr hab
  rw [weightQ,weightQ,qLeg,qLeg,← integral_const_mul]
  refine integral_mono (integrableOn_heinePower _ ha)
    ((integrableOn_heinePower _ ha).const_mul _) fun u => ?_
  have hu : exp (Rate.α s 18) ≤ heineBase (angle s t) u := by
    refine (Real.exp_le_exp.mpr hα).trans ?_
    rw [Real.exp_arcosh ha.le]
    exact add_le_add le_rfl
      (le_mul_of_one_le_right (radial_pos ha).le (Real.one_le_cosh u))
  rw [heinePower,heinePower,neg_mul,exp_neg,exp_natCast_mul,
    Nat.add_assoc k 2 1,pow_add,mul_inv]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (pow_pos (exp_pos _) _) (pow_le_pow_left₀ (exp_pos _).le hu k))
    (inv_pos.mpr (pow_pos (heineBase_pos ha u) _)).le

theorem weightQ_exponential (hs : s ∈ Ioc (35/2:ℝ) 22) (ht : 18 ≤ t) (hn : 2 ≤ n) :
    weightQ s n t ≤ (8^2 * 9^3) * exp (-(n:ℝ) * Rate.α s 18) * (t^3)⁻¹ := by
  have hs₄ : 4 < s := by linarith [hs.1]
  have hd := sub_pos.mpr hs₄
  have hα : exp (Rate.α s 18) ≤ 8 := by
    have h₁ := angle_gt hs₄ (by norm_num : (0:ℝ) < 18)
    have h₂ : angle s 18 ≤ 11/3 := by
      unfold angle
      rw [← le_sub_iff_add_le', div_le_iff₀ hd]
      linarith [hs.1]
    change exp (arcosh (angle s 18)) ≤ 8
    rw [exp_arcosh h₁.le]
    have hr : √(angle s 18 ^ 2 - 1) ≤ 11/3 := by
      apply sqrt_le_iff.mpr
      exact ⟨by norm_num, by nlinarith⟩
    linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ht₀ : 0 < t := by linarith
  have hq := weightQ_strip hs₄ ht k
  have hc : ((s-4)/2)^3 ≤ 9^3 := pow_le_pow_left₀ (by positivity) (by linarith [hs.2]) 3
  have he : exp (-(k:ℝ)*Rate.α s 18) ≤
      exp (-((k+2:ℕ):ℝ)*Rate.α s 18) * 8^2 := by
    have e : -(k:ℝ) * Rate.α s 18 =
        -((k+2:ℕ):ℝ)*Rate.α s 18 + 2 * Rate.α s 18 := by push_cast; ring
    rw [e,Real.exp_add,two_mul,Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hα hα (exp_pos _).le (by norm_num)).trans_eq
      (by ring)) (exp_pos _).le
  have hq₂ := (weightQ_le hs₄ ht₀ (le_refl 2)).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  exact hq.trans ((mul_le_mul he hq₂ (weightQ_pos hs₄ ht₀ _).le (by positivity)).trans_eq (by ring))

/-- The coefficient does not depend on the energy or external spin. -/
def signedConstant (p C : ℝ) :=
  8^2 * 9^3 * C * ∫ t in Ioi (4:ℝ), t ^ (p-3)

theorem signedConstant_nonneg (p : ℝ) (hC : 0 ≤ C) : 0 ≤ signedConstant p C := by
  unfold signedConstant
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht =>
    Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)

theorem signed_transfer_bound (h : Amplitude p A B) (hp : 0 ≤ p) (hp' : p < 2)
    (hs : s ∈ Ioc (35/2:ℝ) 22) (hn : Even n) (hn' : 2 ≤ n) (hC : 0 ≤ C)
    (hl : ∀ t ∈ Ioc (4:ℝ) 18, 0 ≤ (transferJump B s t).im)
    (hh : ∀ t : ℝ, 18 < t → -(C * t ^ p) ≤ (transferJump B s t).im) :
    -(signedConstant p C * exp (-(n:ℝ) * Rate.α s 18)) ≤ (partialWave B n s).im := by
  have hs₄ : 4 < s := by linarith [hs.1]
  have hfac := projectionFactor_pos hs₄
  have hf : projectionFactor s ≤ 1 := by
    have h₁ : 1 ≤ √(s*(s-4)) := Real.le_sqrt_of_sq_le (by nlinarith [hs.1])
    unfold projectionFactor
    exact div_le_one_of_le₀ ((Real.two_le_pi).trans (le_mul_of_one_le_right pi_pos.le h₁))
      (by positivity)
  obtain ⟨hi,he⟩ := jump_im h.toAnalyticBlock hp hp' hs₄ hn' (h.inversion hp hp' hs₄ hn hn')
  let X := exp (-(n:ℝ) * Rate.α s 18)
  let D := 8^2 * 9^3 * C * X
  have hX : 0 < X := Real.exp_pos _
  have hD : 0 ≤ D := by unfold D; positivity
  have hg : Integrable (fun t => t ^ (p-3)) spectrum :=
    integrableOn_Ioi_rpow_of_lt (by linarith : p-3 < -1) (by norm_num : (0:ℝ)<4)
  have hle : (fun t => (-D) * t ^ (p-3)) ≤ᵐ[spectrum]
      fun t => weightQ s n t * (transferJump B s t).im := by
    filter_upwards [ae_spectrum] with t ht
    have ht₀ : 0 < t := by linarith
    have hw := weightQ_pos hs₄ ht₀ n
    rcases le_or_gt t 18 with ht'|ht'
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD)
        (Real.rpow_nonneg ht₀.le _)) (mul_nonneg hw.le (hl t ⟨ht,ht'⟩))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh t ht') hw.le)
    rw [mul_neg, neg_mul, neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_right (weightQ_exponential hs ht'.le hn') (by positivity)).trans_eq ?_
    rw [Real.rpow_sub ht₀,Real.rpow_ofNat]
    unfold D X
    ring
  have hb := integral_mono_ae (hg.const_mul (-D)) hi hle
  rw [integral_const_mul] at hb
  rw [← he]
  have hK : 0 ≤ signedConstant p C := signedConstant_nonneg p hC
  calc
    _ ≤ projectionFactor s * (-(signedConstant p C * X)) :=
      le_mul_of_le_one_left (neg_nonpos.mpr (mul_nonneg hK hX.le)) hf
    _ = projectionFactor s * (-D * ∫ t, t ^ (p-3) ∂spectrum) := by
      unfold signedConstant D spectrum
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hfac.le

end Froissart
