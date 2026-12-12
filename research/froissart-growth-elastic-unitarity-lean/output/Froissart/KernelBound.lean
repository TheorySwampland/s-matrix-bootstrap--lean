module

public import Froissart.KernelTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial weights at the moving edge

Dominate a kernel depending simultaneously on both rapidities by a function
of their sum deficit. Integrating one of the two input weights absorbs the
other weight and the output weight. Both estimates retain the full positive
quadrant and apply also when the deficit is negative.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set

namespace Froissart.Kernel

def ray : Measure ℝ := volume.restrict (Ioi (0:ℝ))

instance : SigmaFinite ray := by unfold ray; infer_instance

theorem ray_pair : ∀ᵐ v ∂ray.prod ray, 0 < v.1 ∧ 0 < v.2 := by
  unfold ray
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

def w (u : ℝ) := (Ioi (0:ℝ)).indicator (fun x => ((1+x)^2)⁻¹) u

theorem w_pos {u : ℝ} (hu : 0 < u) : w u = ((1+u)^2)⁻¹ :=
  indicator_of_mem (mem_Ioi.mpr hu) _

theorem w_nonneg (u : ℝ) : 0 ≤ w u :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) _

theorem w_measurable : Measurable w :=
  (show Measurable (fun x : ℝ => ((1+x)^2)⁻¹) by fun_prop).indicator measurableSet_Ioi

theorem w_integral : (∫ u, w u) = 1 := by
  let f := (Ioi (1:ℝ)).indicator (fun t => t ^ (-2:ℝ))
  have h : w = fun u => f (u+1) := by
    funext u
    unfold f
    by_cases hu : 0 < u
    · rw [w_pos hu, indicator_of_mem (show u+1 ∈ Ioi (1:ℝ) by simpa), add_comm u,
        Real.rpow_neg (by positivity), Real.rpow_two]
    · rw [w, indicator_of_notMem (show u ∉ Ioi (0:ℝ) from hu),
        indicator_of_notMem (show u+1 ∉ Ioi (1:ℝ) by simpa using hu)]
  rw [h,integral_add_right_eq_self]
  unfold f
  rw [integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem w_integrable : Integrable w :=
  Integrable.of_integral_ne_zero (w_integral.trans_ne one_ne_zero)

def slice (R : ℝ) (H : ℝ → ℝ) (u : ℝ × ℝ) := w u.1 * H (R-u.1-u.2)

variable {R : ℝ} {H : ℝ → ℝ}

theorem slice_nonneg (hp : ∀ d, 0 ≤ H d) (u : ℝ × ℝ) : 0 ≤ slice R H u :=
  mul_nonneg (w_nonneg _) (hp _)

theorem slice_integrable (hm : Measurable H) (hi : Integrable H) (R : ℝ) :
    Integrable (slice R H) (volume.prod volume) := by
  have hs : Measurable (slice R H) :=
    (w_measurable.comp measurable_fst).mul (hm.comp (by fun_prop :
      Measurable (fun u : ℝ × ℝ => R-u.1-u.2)))
  rw [integrable_prod_iff hs.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun u => (hi.comp_sub_left (R-u)).const_mul (w u)),?_⟩
  simp only [slice,norm_mul,integral_const_mul,
    integral_sub_left_eq_self (fun t => ‖H t‖) volume]
  exact w_integrable.norm.mul_const _

theorem slice_integral (hm : Measurable H) (hi : Integrable H) (R : ℝ) :
    (∫ u, slice R H u ∂volume.prod volume) = ∫ d, H d := by
  rw [integral_prod _ (slice_integrable hm hi R)]
  simp only [slice,integral_const_mul,integral_sub_left_eq_self H volume,
    integral_mul_const,w_integral,one_mul]

/-- Cost is saturated at one for negative arguments. -/
theorem cost_one (R : ℝ) : 1 ≤ cost R :=
  one_le_pow₀ (le_add_of_nonneg_right (le_max_left _ _))

theorem cost_pos (R : ℝ) : 0 < cost R := zero_lt_one.trans_le (cost_one R)

theorem cost_split {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (R : ℝ) :
    cost R ≤ 2 * cost (R-u-v) * ((1+u)^2 + (1+v)^2) := by
  let D := max 0 (R-u-v)
  have hD : 0 ≤ D := le_max_left _ _
  have hl : 1 + max 0 R ≤ (1+D)*((1+u)+(1+v)) := by
    have hh : max 0 R ≤ D+u+v := max_le (by positivity)
      (by linarith [show R-u-v ≤ D from le_max_right _ _])
    nlinarith [mul_nonneg hD hu,mul_nonneg hD hv]
  refine (pow_le_pow_left₀ (by positivity) hl 2).trans ?_
  rw [mul_pow]
  have h : ((1+u)+(1+v))^2 ≤ 2*((1+u)^2+(1+v)^2) := by nlinarith [sq_nonneg (u-v)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (1+D))).trans_eq
    (by change _ = 2 * (1+D)^2 * _; ring)

def major (R : ℝ) (H : ℝ → ℝ) (u : ℝ × ℝ) := 2 * (slice R H u + slice R H u.swap)

theorem major_integrable (hm : Measurable H) (hi : Integrable H) (R : ℝ) :
    Integrable (major R H) (volume.prod volume) := by
  have hh := slice_integrable hm hi R
  exact (hh.add hh.swap).const_mul _

theorem major_integral (hm : Measurable H) (hi : Integrable H) (hp : ∀ d, 0 ≤ H d) (R : ℝ) :
    (∫ u, major R H u ∂ray.prod ray) ≤ 4 * ∫ d, H d := by
  unfold ray
  rw [Measure.prod_restrict]
  refine (setIntegral_le_integral (major_integrable hm hi R)
    (Eventually.of_forall fun u => mul_nonneg (by norm_num)
      (add_nonneg (slice_nonneg hp _) (slice_nonneg hp _)))).trans_eq ?_
  have hh := slice_integrable hm hi R
  unfold major
  rw [integral_const_mul,integral_add hh (show Integrable
    (fun v => slice R H v.swap) (volume.prod volume) from hh.swap),
    integral_prod_swap,slice_integral hm hi R]
  ring

variable {F : ℝ × ℝ → ℝ}

theorem majorizes (_hp : ∀ d, 0 ≤ H d) (hf : ∀ u v : ℝ, 0 < u → 0 < v →
    cost (R-u-v) * ‖F (u,v)‖ ≤ w u * w v * H (R-u-v)) :
    ∀ᵐ u ∂ray.prod ray, ‖cost R * F u‖ ≤ major R H u := by
  filter_upwards [ray_pair] with z hz
  obtain ⟨u,v⟩ := z
  obtain ⟨hu,hv⟩ := hz
  change 0 < u at hu
  change 0 < v at hv
  have ha : 0 < 1+u := by positivity
  have hb : 0 < 1+v := by positivity
  have hr := cost_pos R
  rw [norm_mul, Real.norm_of_nonneg hr.le]
  calc
    _ ≤ 2 * cost (R-u-v) * ((1+u)^2+(1+v)^2) * ‖F (u,v)‖ :=
      mul_le_mul_of_nonneg_right (cost_split hu.le hv.le R) (norm_nonneg _)
    _ = 2 * ((1+u)^2+(1+v)^2) * (cost (R-u-v)*‖F (u,v)‖) := by ring
    _ ≤ 2 * ((1+u)^2+(1+v)^2) * (w u*w v*H (R-u-v)) :=
      mul_le_mul_of_nonneg_left (hf u v hu hv) (by positivity)
    _ = _ := by
      simp only [major,slice,Prod.swap,w_pos hu,w_pos hv,sub_right_comm R v u]
      field_simp
      ring

/-- A common integrable envelope implies absolute integrability and an
output bound for an arbitrary measured integrand depending on both inputs. -/
theorem bound (hm : Measurable H) (hi : Integrable H) (hp : ∀ d, 0 ≤ H d)
    (hmF : AEStronglyMeasurable F (ray.prod ray))
    (hf : ∀ u v : ℝ, 0 < u → 0 < v →
      cost (R-u-v) * ‖F (u,v)‖ ≤ w u * w v * H (R-u-v)) :
    Integrable F (ray.prod ray) ∧
      cost R * ‖∫ u, F u ∂ray.prod ray‖ ≤ 4 * ∫ d, H d := by
  have hM : Integrable (major R H) (ray.prod ray) := by
    unfold ray
    rw [Measure.prod_restrict]
    exact (major_integrable hm hi R).integrableOn
  have hg := majorizes hp hf
  have hpos := cost_pos R
  have hG : Integrable (fun u => cost R * F u) (ray.prod ray) :=
    hM.mono' (hmF.const_mul _) hg
  constructor
  · have hx := hG.const_mul (cost R)⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul] using hx
  rw [← Real.norm_of_nonneg hpos.le,← norm_mul,← integral_const_mul]
  exact (norm_integral_le_of_norm_le hM hg).trans (major_integral hm hi hp R)

/-- The positive singular envelope is measurable even at its moving endpoint. -/
theorem k_measurable : Measurable k := by unfold k; fun_prop

theorem envelope_measurable (h : ℝ) : Measurable (envelope h) := by
  have hk := k_measurable
  have hh := hk.comp (measurable_id'.add_const h)
  exact ((continuous_abs.measurable.comp (hh.sub hk)).const_mul _).add (hh.const_mul _)

end Froissart.Kernel
