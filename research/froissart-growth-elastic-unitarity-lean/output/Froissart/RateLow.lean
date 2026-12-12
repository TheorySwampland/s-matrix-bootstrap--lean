module

public import Froissart.RateLowIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The compact contribution in the physical Hölder norm

There is one transfer estimate across both light endpoints, both heavy
endpoints and the open gap. The normalization is made inside the integral.
The common tail b^(-5/4) results from the two subtractions and the uniform
b^(7/4) bounds on the full charts.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Froissart.Rate

def lowTail : ℝ := ∫ b in Ioi (144/7:ℝ), b ^ ((-5:ℝ)/4)
def lowMajorant : ℝ := 2 * lowBound * (chartCost 1 + realChartCost 1)
def lowCost : ℝ := ‖lowScale‖ * lowMajorant * lowTail

variable {f : ℝ → ℝ → ℝ} {M y t v u b : ℝ}

theorem lowTail_nonneg : 0 ≤ lowTail :=
  integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun b hb =>
    Real.rpow_nonneg (by linarith [mem_Ioi.mp hb] : 0 ≤ b) _)

theorem lowMajorant_nonneg : 0 ≤ lowMajorant :=
  mul_nonneg (mul_nonneg (by norm_num) lowBound_nonneg)
    (add_nonneg (chartCost_nonneg zero_le_one) realChartCost_nonneg)

theorem lowCost_nonneg : 0 ≤ lowCost :=
  mul_nonneg (mul_nonneg (norm_nonneg _) lowMajorant_nonneg) lowTail_nonneg

theorem lowPower (hb : 0 < b) : (b^3)⁻¹ * b ^ ((7:ℝ)/4) = b ^ ((-5:ℝ)/4) := by
  rw [show (-5:ℝ)/4 = 7/4 - 3 by norm_num, Real.rpow_sub hb, Real.rpow_ofNat,
    div_eq_inv_mul (b ^ ((7:ℝ)/4)) (b^3)]

theorem lowIntegral_bound {G : ℝ → ℂ} {C : ℝ}
    (h : ∀ b : ℝ, 144/7 < b → ‖G b‖ ≤ C * b ^ ((-5:ℝ)/4)) :
    ‖lowScale * ∫ b in Ioi (144/7:ℝ), G b‖ ≤ ‖lowScale‖ * C * lowTail := by
  have hi : Integrable (fun b : ℝ => b ^ ((-5:ℝ)/4)) (volume.restrict (Ioi (144/7:ℝ))) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hh := norm_integral_le_of_norm_le (f := G) (hi.const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi h)
  rw [integral_const_mul] at hh
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

theorem Spatial.low_integrand_size (h : Spatial f M) (hb : 144/7 < b)
    (ht : t ∈ Icc (4:ℝ) 18) (hy : y ∈ Icc (4:ℝ) 40) :
    ‖lowIntegrand f y t b‖ ≤ lowMajorant * M * b ^ ((-5:ℝ)/4) := by
  have hM := h.nonneg
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ := zero_lt_one.trans_le hb₁
  have hK := lowBound_nonneg
  have hR := realChartCost_nonneg
  have hc := chartCost_nonneg zero_le_one
  have hl := lowBound_size (lowBox_mem hb ht hy)
  rw [lowIntegrand_eq f hb hy.1 ht, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (b^3)⁻¹), Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hl (h.jump_size hb₁ y) (norm_nonneg _) hK) (by positivity))
  rw [← lowPower hb₀]
  unfold lowMajorant
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR)
      (by positivity : 0 ≤ 2 * lowBound)) hM) (by positivity))
  exact le_of_eq (by ring)

theorem Spatial.low_integrand_dist (h : Spatial f M) (hb : 144/7 < b)
    (ht : t ∈ Icc (4:ℝ) 18) (hu : u ∈ Icc (4:ℝ) 18)
    (hy : y ∈ Icc (4:ℝ) 40) (hv : v ∈ Icc (4:ℝ) 40) :
    ‖lowIntegrand f y t b - lowIntegrand f v u b‖ ≤
      lowMajorant * M * (max |t-u| |y-v|) ^ eighth * b ^ ((-5:ℝ)/4) := by
  let d := max |t-u| |y-v|
  have hM := h.nonneg
  have hd : 0 ≤ d := (abs_nonneg _).trans (le_max_left _ _)
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ := zero_lt_one.trans_le hb₁
  have hK := lowBound_nonneg
  have hR := realChartCost_nonneg
  have hc := chartCost_nonneg zero_le_one
  have ht' := lowBox_mem hb ht hy
  have hu' := lowBox_mem hb hu hv
  have hdiff := lowBound_dist ht' hu'
  have he : dist (b⁻¹,t,y) (b⁻¹,u,v) = d := by
    rw [Prod.dist_eq, Prod.dist_eq]
    change max (dist b⁻¹ b⁻¹) (max (dist t u) (dist y v)) = d
    rw [dist_self, Real.dist_eq, Real.dist_eq, max_eq_right hd]
  rw [he] at hdiff
  have hd' : |y-v| ^ eighth ≤ d ^ eighth :=
    Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) (by norm_num [eighth])
  have hj := (h.jump_space hb₁ y v).trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  rw [lowIntegrand_eq f hb hy.1 ht, lowIntegrand_eq f hb hv.1 hu, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (b^3)⁻¹), ← dist_eq_norm]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((transfer_scale_dist _ _ _ _).trans (add_le_add
      (mul_le_mul (lowBound_size ht') hj dist_nonneg hK)
      (mul_le_mul hdiff (h.jump_size hb₁ v) (norm_nonneg _) (by positivity)))) (by positivity))
  rw [← lowPower hb₀]
  exact le_of_eq (by unfold lowMajorant d; ring)

theorem Spatial.low_size (h : Spatial f M) (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    ‖lowValue f y t‖ ≤ lowCost * M := by
  rcases le_or_gt y 40 with hv | hv
  · exact (lowIntegral_bound (G := lowIntegrand f y t)
      (fun _ hb => h.low_integrand_size hb ht ⟨hy,hv⟩)).trans_eq (by unfold lowCost; ring)
  rw [h.low_zero (by linarith : 20 < y), norm_zero]
  exact mul_nonneg lowCost_nonneg h.nonneg

theorem Spatial.low_dist (h : Spatial f M) (hd : DelayedRows (weighted f) (144/7))
    (ht : t ∈ Icc (4:ℝ) 18) (hu : u ∈ Icc (4:ℝ) 18)
    (hy : y ∈ Icc (4:ℝ) 40) (hv : v ∈ Icc (4:ℝ) 40) :
    dist (lowValue f y t) (lowValue f v u) ≤ lowCost * M * (max |t-u| |y-v|) ^ eighth := by
  rw [dist_eq_norm, lowValue, lowValue, ← mul_sub, ← integral_sub
    (h.low_integral hd hy.1 ht).1 (h.low_integral hd hv.1 hu).1]
  apply le_trans (lowIntegral_bound (G := fun b => lowIntegrand f y t b - lowIntegrand f v u b)
    (fun _ hb => h.low_integrand_dist hb ht hu hy hv))
  exact le_of_eq (by unfold lowCost; ring)

theorem Spatial.low_space (h : Spatial f M) (hd : DelayedRows (weighted f) (144/7))
    (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) (hu : u ∈ Icc (4:ℝ) 18) :
    dist (lowValue f y t) (lowValue f y u) ≤ lowCost * M * |t-u| ^ eighth := by
  rcases le_or_gt y 40 with hv | hv
  · simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (t-u))] using
      h.low_dist hd ht hu ⟨hy,hv⟩ ⟨hy,hv⟩
  rw [h.low_zero (by linarith : 20 < y), h.low_zero (by linarith : 20 < y), dist_self]
  exact mul_nonneg (mul_nonneg lowCost_nonneg h.nonneg) (by positivity)

theorem Spatial.low_energy (h : Spatial f M) (hd : DelayedRows (weighted f) (144/7))
    (hy : 4 ≤ y) (hv : y ≤ v) (ht : t ∈ Icc (4:ℝ) 18) :
    dist (lowValue f v t) (lowValue f y t) ≤
      40 * lowCost * M * log (v/y) ^ eighth := by
  have hy₀ : 0 < y := by linarith
  have hv₀ := hy₀.trans_le hv
  have hM := h.nonneg
  have hc := lowCost_nonneg
  have hl := Real.log_nonneg ((one_le_div hy₀).mpr hv)
  rcases le_or_gt y 20 with hy' | hy'
  case inr =>
    rw [h.low_zero (hy'.trans_le hv), h.low_zero hy', dist_self]
    positivity
  rcases le_total v (2*y) with hv' | hv'
  · have h₁ : v ≤ 40 := by linarith
    have h₂ : y ≤ 40 := by linarith
    have he := h.low_dist hd ht ht ⟨hy.trans hv,h₁⟩ ⟨hy,h₂⟩
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at he
    have hlog : |v-y| ≤ 40 * log (v/y) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hv)]
      apply le_trans _ (mul_le_mul_of_nonneg_right h₁ hl)
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (div_pos hv₀ hy₀)) hv₀.le)
      rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hv₀.ne']
    have hp := Real.rpow_le_rpow (abs_nonneg _) hlog (by norm_num [eighth] : 0 ≤ eighth)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 40) hl] at hp
    apply he.trans
    apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ lowCost*M))
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 40)
        (by norm_num [eighth] : eighth ≤ 1)) (by positivity : 0 ≤ log (v/y) ^ eighth))
      (by positivity : 0 ≤ lowCost*M))
    exact le_of_eq (by ring)
  · have hh : 1/2 ≤ log (v/y) := by
      apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2) ((le_div_iff₀ hy₀).mpr hv'))
      exact le_trans (le_of_eq (by norm_num)) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2))
    have hp : 1/2 ≤ log (v/y) ^ eighth := by
      apply le_trans _ (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) hh
        (by norm_num [eighth] : 0 ≤ eighth))
      exact Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num [eighth])
    apply (dist_le_norm_add_norm _ _).trans
    apply (add_le_add (h.low_size (hy.trans hv) ht) (h.low_size hy ht)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 40*lowCost*M))
    linarith only [mul_nonneg hc hM]

end Froissart.Rate
