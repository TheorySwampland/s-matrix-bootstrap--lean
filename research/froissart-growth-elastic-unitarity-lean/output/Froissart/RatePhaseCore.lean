module

public import Froissart.RateExtend
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the matched power on the upper light bank

The singularity is canceled algebraically in the original transfer variable.
The identity includes x = t. A dominated vertical limit turns the cancellation
into an exact boundary formula and requires no pointwise principal value.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Froissart.Cauchy
open scoped Topology Interval

namespace Froissart.Rate

variable {x t : ℝ}

/-- A vertical limit with an exactly canceled pole. The densities may have
different regularity exponents. This identity also holds at support endpoints. -/
theorem bank_cancel {f g H : ℝ → ℂ} {α β A B : ℝ} (hf : Regular f α A)
    (hg : Regular g β B) (hH : Integrable H) (a : ℂ)
    (he : ∀ x : ℝ, f x - a * g x = ((x : ℂ) - t) * H x) :
    bank f true t - a * bank g true t = ∫ x, H x := by
  let z := fun δ : ℝ => (t : ℂ) + δ * Complex.I
  let F := fun δ x => kernel (z δ) x * (f x - a * g x)
  have hz (δ : ℝ) (hδ : 0 < δ) : (z δ).im ≠ 0 := by simpa [z] using hδ.ne'
  have hi (δ : ℝ) (hδ : 0 < δ) : Integrable (F δ) :=
    integrable_kernel_smul (hf.integral.sub (hg.integral.const_mul a)) (hz δ hδ)
  have hb (δ : ℝ) (hδ : 0 < δ) (x : ℝ) : ‖F δ x‖ ≤ ‖H x‖ := by
    have hd := norm_pos_iff.mpr (denom_ne (hz δ hδ) x)
    have hx : ‖(x:ℂ) - t‖ ≤ ‖(x:ℂ) - z δ‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa [z] using horizontal_le (z δ) x
    unfold F
    rw [he x, norm_mul, norm_mul, kernel, norm_inv, ← mul_assoc]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [inv_mul_le_iff₀ hd, mul_one]
    exact hx
  have ht : Tendsto (fun δ : ℝ => ∫ x, F δ x) (𝓝[>] 0) (𝓝 (∫ x, H x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖H x‖)
      (eventually_mem_nhdsWithin.mono fun δ hδ => (hi δ hδ).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun δ hδ => ae_of_all _ (hb δ hδ)) hH.norm ?_
    filter_upwards [volume.ae_ne t] with x hx
    have hd : (x : ℂ) - (t : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hx (Complex.ofReal_injective h))
    have hz₀ : z 0 = t := by simp [z]
    have hc : ContinuousAt (fun δ => (x:ℂ) - z δ) 0 := by unfold z; fun_prop
    have hF : ContinuousAt (fun δ => F δ x) 0 :=
      (hc.inv₀ (by rw [hz₀]; exact hd)).mul continuousAt_const
    have he₀ : F 0 x = H x := by
      unfold F
      rw [kernel, hz₀, he x, inv_mul_cancel_left₀ hd]
    rw [← he₀]
    exact hF.tendsto.mono_left nhdsWithin_le_nhds
  have hf' := (hf.limit true (real_side true t)).comp (to_upper t)
  have hg' := (hg.limit true (real_side true t)).comp (to_upper t)
  apply tendsto_nhds_unique (hf'.sub (hg'.const_mul a))
  refine ht.congr' (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  change (∫ x, F δ x) = transform f (z δ) - a * transform g (z δ)
  have h₁ := integrable_kernel_smul hf.integral (hz δ hδ)
  have h₂ := (integrable_kernel_smul hg.integral (hz δ hδ)).const_mul a
  rw [transform, transform, ← integral_const_mul, ← integral_sub h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold F
  simp only [smul_eq_mul]
  ring

/-- Real evaluation of the finite counterterm on the light interval. -/
def seriesValue (n : ℕ) (t x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, coefficient j x * r t ^ (j+1)

def phaseExtra (n : ℕ) (t x : ℝ) : ℝ :=
  tailCoeff n x * r t / (1-r t*r x)

theorem coefficient_identity (hx : x ∈ Icc (4:ℝ) 18) (n : ℕ) :
    r x ^ n * coefficient n x = 2/d + tailCoeff n x := by
  let u := r x
  have hu : 0 < u := r_pos x
  have hu' : u < 1 := r_lt_one (light_support hx).2
  have hsub : 0 < 1-u^2 := by nlinarith
  have hd : 0 < d := by norm_num [d]
  have he : (u^2)^(n+1) = (u^n*u)^2 := by
    rw [← pow_mul, mul_comm 2 (n+1), pow_mul, pow_succ u n]
  have hp : u ^ n * (u⁻¹ ^ (n+1) - u ^ (n+1)) = u⁻¹ * (1-(u^2)^(n+1)) := by
    rw [inv_pow, he, pow_succ u n]
    field_simp
  have hq : u⁻¹ - u = u⁻¹ * (1-u^2) := by field_simp
  have hsum : 1-(u^2)^(n+1) =
      (∑ j ∈ Finset.range (n+1), (u^2)^j) * (1-u^2) :=
    (geom_sum_mul_neg (u^2) (n+1)).symm
  calc
    _ = 2/d * ∑ j ∈ Finset.range (n+1), (u^2)^j := by
      change u ^ n * (2 / d / (u⁻¹-u) * (u⁻¹ ^ (n+1) - u ^ (n+1))) = _
      rw [mul_left_comm, hp, hsum, hq]
      field_simp
    _ = _ := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ', pow_zero, ← Finset.mul_sum]
      unfold u tailCoeff
      ring

theorem tailCoeff_step (x : ℝ) (n : ℕ) :
    tailCoeff (n+1) x = r x ^ 2 * (2/d + tailCoeff n x) := by
  rw [tailCoeff, tailCoeff, Finset.sum_range_succ']
  simp only [pow_succ', pow_zero, ← Finset.mul_sum]
  ring

theorem phase_denominator (hx : x ∈ Icc (4:ℝ) 18) (ht : t ≤ 18) :
    1 - r 18 ≤ 1 - r t * r x := by
  have h : r t < 1 := r_lt_one (by unfold c d; linarith)
  exact sub_le_sub_left ((mul_le_of_le_one_left (r_pos _).le h.le).trans
    (r_light_bounds hx).2) _

theorem phase_denominator_pos (hx : x ∈ Icc (4:ℝ) 18) (ht : t ≤ 18) :
    0 < 1 - r t * r x :=
  (sub_pos.mpr (r_lt_one (by norm_num [c,d] : (18:ℝ) < c-d))).trans_le (phase_denominator hx ht)

theorem phase_step (hx : x ∈ Icc (4:ℝ) 18) (ht : t ≤ 18) (n : ℕ) :
    r x - r t = (x-t) * (r x * (2/d + tailCoeff n x) * r t +
      r t * phaseExtra (n+1) t x - r x * phaseExtra n t x) := by
  have hd : 0 < d := by norm_num [d]
  have hg := phase_denominator_pos hx ht
  have he := r_diff (light_support hx).2.le (show t ≤ c-d by unfold c d; linarith)
  rw [phaseExtra, phaseExtra, tailCoeff_step]
  have h₁ : r x * (2/d + tailCoeff n x) * r t +
      r t * (r x ^ 2 * (2/d + tailCoeff n x) * r t / (1-r t*r x)) -
      r x * (tailCoeff n x * r t / (1-r t*r x)) =
      2 * r t * r x / (d * (1-r t*r x)) := by
    simp only [div_eq_mul_inv,mul_inv]
    linear_combination -(r x*r t*(2*d⁻¹ + tailCoeff n x)) * (mul_inv_cancel₀ hg.ne')
  rw [h₁,← mul_div_assoc,eq_div_iff (mul_pos hd hg).ne']
  linear_combination -he

/-- Clearing the singular denominator gives a polynomial identity, including
the diagonal and the switch point at transfer 17. -/
theorem phase_cancellation (hx : x ∈ Icc (4:ℝ) 18) (ht : t ≤ 18) (n : ℕ) :
    r x ^ n - r t ^ n =
      (x-t) * (r x ^ n * seriesValue n t x + r t ^ n * phaseExtra n t x) := by
  induction n with
  | zero => simp [seriesValue, phaseExtra, tailCoeff]
  | succ n ih =>
    have hs : seriesValue (n+1) t x = seriesValue n t x + coefficient n x * r t ^ (n+1) := by
      simp only [seriesValue, Finset.sum_range_succ]
    rw [hs]
    linear_combination r x * ih + (r t ^ n) * phase_step hx ht n -
      ((x-t) * r x * r t ^ (n+1)) * coefficient_identity hx n

theorem seriesValue_continuous (n : ℕ) (t : ℝ) :
    ContinuousOn (seriesValue n t) (Icc 4 18) := by
  unfold seriesValue
  exact continuousOn_finsetSum _ fun k _ => (continuousOn_coefficient k).mul continuousOn_const

theorem phaseExtra_continuous (ht : t ≤ 18) (n : ℕ) :
    ContinuousOn (phaseExtra n t) (Icc 4 18) := by
  have hr : ContinuousOn r (Icc 4 18) := r_continuousOn.mono (fun _ hx => (light_support hx).2)
  have hh : ContinuousOn (tailCoeff n) (Icc 4 18) := by
    unfold tailCoeff
    exact (continuousOn_const.mul (hr.pow 2)).mul
      (continuousOn_finsetSum _ fun k _ => (hr.pow 2).pow k)
  exact (hh.mul continuousOn_const).div
    (continuousOn_const.sub (continuousOn_const.mul hr))
      (fun _ hx => (phase_denominator_pos hx ht).ne')

theorem seriesValue_integral {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc 4 18)) (n : ℕ) (t : ℝ) :
    modes σ n (r t) = ((∫ x in (4:ℝ)..18, σ x * seriesValue n t x : ℝ) : ℂ) := by
  rw [← integral_counter hσ, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [counter, seriesValue, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]

theorem integral_light (g : ℝ → ℝ) :
    (∫ x, light g x) = ((∫ x in (4:ℝ)..18, g x : ℝ) : ℂ) := by
  rw [light, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by norm_num : (4:ℝ) ≤ 18)]

def extraIntegral (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x in (4:ℝ)..18, g x * phaseExtra n t x

/-- A real matched factor times the upper Cauchy bank, plus a uniformly
bounded real remainder. The exponent of the input density is unrestricted. -/
theorem chartRow_phase {σ g : ℝ → ℝ} {μ M C a : ℝ} {n : ℕ}
    (hσ : Regular (light σ) μ M) (hg : Slice g C) (ht : t ≤ 18)
    (hmatch : ∀ x ∈ Icc (4:ℝ) 18, σ x = a * r x ^ n * g x) :
    chartRow σ n 0 true t =
      ((a * r t ^ n / π : ℝ) : ℂ) * (bank (light g) true t + (extraIntegral g n t : ℂ)) := by
  let H := fun x => σ x * seriesValue n t x + (a * r t ^ n) * (g x * phaseExtra n t x)
  have hc : ContinuousOn σ (Icc 4 18) := by
    apply ContinuousOn.congr (Complex.continuous_re.comp hσ.continuous).continuousOn
    intro x hx
    simp [light, hx]
  have hH₁ := hc.mul (seriesValue_continuous n t)
  have hH₂ := hg.continuous.mul (phaseExtra_continuous ht n)
  have hH : ContinuousOn H (Icc 4 18) := hH₁.add (continuousOn_const.mul hH₂)
  have he (x : ℝ) : light σ x - ((a * r t ^ n : ℝ) : ℂ) * light g x =
      ((x:ℂ) - t) * light H x := by
    by_cases hx : x ∈ Icc (4:ℝ) 18
    · have hreal : σ x - a * r t ^ n * g x = (x-t)*H x := by
        unfold H
        rw [hmatch x hx]
        linear_combination (a * g x) * phase_cancellation hx ht n
      simp only [light, indicator_of_mem hx]
      exact_mod_cast hreal
    · simp [light, hx]
  have hp := bank_cancel hσ hg.regular (integrable_light hH) _ he
  rw [integral_light] at hp
  have hsum : (∫ x in (4:ℝ)..18, H x) =
      (∫ x in (4:ℝ)..18, σ x * seriesValue n t x) + a * r t ^ n * extraIntegral g n t := by
    unfold H extraIntegral
    have hI : IntervalIntegrable (fun x => σ x * seriesValue n t x) volume 4 18 :=
      hH₁.intervalIntegrable_of_Icc (by norm_num)
    have hJ : IntervalIntegrable (fun x => (a * r t ^ n) * (g x * phaseExtra n t x)) volume 4 18 :=
      (continuousOn_const.mul hH₂).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_add hI hJ, intervalIntegral.integral_const_mul]
  rw [hsum, Complex.ofReal_add, Complex.ofReal_mul (a * r t ^ n),
    ← seriesValue_integral hc n t] at hp
  rw [chartRow, conformal_real true (show t < c-d by unfold c d; linarith)]
  simp only [modeMix, sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
  rw [sub_eq_iff_eq_add.mp hp, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
  ring

end Froissart.Rate
