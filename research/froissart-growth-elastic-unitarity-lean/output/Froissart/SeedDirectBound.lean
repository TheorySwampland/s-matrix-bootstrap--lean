module

public import Froissart.SeedDirectBoundCore
public import Froissart.SeedDampingValue
public import Froissart.SeedL1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three pointwise estimates for the physical direct summand

The full forward peak uses the entire divided difference. At every
strictly negative transfer we also use the two powers gained by the
chosen probability average. Both estimates apply to the same integral.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedDirect

open Set Real
open SeedSheet (S a)
open SeedTrajectory (value g)
open SeedLog (physicalH physicalh physicalh_nonneg physicalH_im physical_log_ge
  two_le_physicalh log_le_physicalH_norm physicalH_norm_le exp_physicalh_half_le)

variable {s t K : ℝ}

private def axisRoot (t : ℝ) : ℂ := Complex.I * (↑(√(-t)) : ℂ)

private theorem axisRoot_sq (ht : t ≤ 0) : axisRoot t ^ 2 = (t : ℂ) := by
  simpa only [axisRoot, Complex.ofReal_neg, neg_neg] using
    SeedDamping.iw_sqrt_sq (neg_nonneg.mpr ht)

private theorem axisRoot_re (t : ℝ) : (axisRoot t).re = 0 := by
  simp [axisRoot, Complex.mul_re]

private theorem axisRoot_norm (t : ℝ) : ‖axisRoot t‖ = √(-t) := by
  rw [axisRoot, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]

private theorem physical_pair (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    (value false t (axisRoot t) * physicalH s t / 2).re ≤ g * π ∧
    (value false t (-axisRoot t) * physicalH s t / 2).re ≤ g * π := by
  have hπ : |(physicalH s t).im| ≤ π := by
    rw [physicalH_im hs ht, abs_neg, abs_of_pos pi_pos]
  have hH : 0 ≤ (physicalH s t).re := physicalh_nonneg hs ht
  have hq := axisRoot_sq ht.2
  exact ⟨SeedDamping.value_product_re_le false hq (axisRoot_re t) hH hπ,
    SeedDamping.value_product_re_le false ((neg_sq _).trans hq)
      (by rw [Complex.neg_re, axisRoot_re, neg_zero]) hH hπ⟩

private theorem physical_norm_ge (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    1 ≤ ‖physicalH s t‖ :=
  (by norm_num : (1 : ℝ) ≤ 2).trans
    ((two_le_physicalh hs ht).trans (Complex.re_le_norm _))

private theorem high_ge (hs : exp 16 + 100 ≤ s) : 19 ≤ s := by
  linarith only [hs, exp_pos 16]

/-- The flat estimate remains valid at zero and on the full physical segment. -/
theorem direct_small (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    ‖direct SeedAverage.ν s t‖ ≤ 9 * forwardCost * s * log s ^ 2 := by
  obtain ⟨hp, hm⟩ := physical_pair hs ht
  have hi := integral_forward_le false (axisRoot_sq ht.2) hp hm
  have he : exp ((physicalH s t).re / 2) ≤ s := exp_physicalh_half_le hs ht
  rw [direct_real, SeedOptical.piece_eq, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (beta_le_one false ht.2)).trans (hi.trans ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (physicalH_norm_le hs ht) 2) forwardCost_nonneg)
    he (exp_pos _).le (mul_nonneg forwardCost_nonneg (sq_nonneg _))).trans_eq ?_
  ring

/-- The estimate before multiplying by the damping factor. One constant works
on the whole open negative transfer interval and for every high energy. -/
structure InverseEstimate (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ s : ℝ, exp 16 + 100 ≤ s → ∀ t ∈ Icc (4 - s) 0, t < 0 →
    ‖SeedTrajectory.integral SeedAverage.ν (S false t, (t : ℂ), physicalH s t)‖ ≤
      K * s / (√(-t) * (min (√(-t)) 1) ^ 2 * ‖physicalH s t‖)

theorem exists_inverse : ∃ K : ℝ, InverseEstimate K := by
  obtain ⟨c, hc, hfreq⟩ := SeedDamping.exists_value_product_lower
  refine ⟨inverseCost c, inverseCost_nonneg c, ?_⟩
  intro s hs t ht ht₀
  have hq := axisRoot_sq ht.2
  have hq₀ : 0 < ‖axisRoot t‖ := by rw [axisRoot_norm]; exact sqrt_pos.mpr (neg_pos.mpr ht₀)
  have hH := zero_lt_one.trans_le (physical_norm_ge hs ht)
  obtain ⟨hp, hm⟩ := physical_pair hs ht
  have hp' := hfreq false hq (axisRoot_re t) (physicalH s t)
  have hm' := hfreq false ((neg_sq _).trans hq)
    (by rw [Complex.neg_re, axisRoot_re, neg_zero]) (physicalH s t)
  rw [norm_neg] at hm'
  have hi := integral_inverse_le false hc hq hq₀ hH hp hm hp' hm'
  rw [axisRoot_norm] at hi
  exact hi.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_physicalh_half_le hs ht) (inverseCost_nonneg c))
    (by positivity))

/-- On 0 < −t ≤ 1 the lower bound on the logarithm supplies the remaining
inverse power of log s. -/
theorem InverseEstimate.middle (h : InverseEstimate K)
    (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) (hy : -t ∈ Ioc (0 : ℝ) 1) :
    ‖direct SeedAverage.ν s t‖ ≤ K * s / (log s * (√(-t)) ^ 3) := by
  have hs₀ : 0 < s := by linarith only [high_ge hs]
  have hL : 0 < log s := by linarith only [physical_log_ge hs]
  have hr := sqrt_pos.mpr hy.1
  have hr₁ : √(-t) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hy.2⟩
  have hi := h.bound s hs t ht (neg_pos.mp hy.1)
  rw [min_eq_left hr₁] at hi
  rw [direct_real, SeedOptical.piece_eq, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (beta_le_one false ht.2)).trans (hi.trans ?_)
  apply div_le_div_of_nonneg_left (mul_nonneg h.nonneg hs₀.le) (mul_pos hL (pow_pos hr 3))
  rw [show log s * (√(-t)) ^ 3 = √(-t) * (√(-t)) ^ 2 * log s by ring]
  exact mul_le_mul_of_nonneg_left (log_le_physicalH_norm hs ht hy.2) (by positivity)

/-- For −t ≥ 1 the inverse-frequency estimate no longer costs a logarithm.
The eighth power of −t in the denominator is retained first. -/
theorem InverseEstimate.tail_power (h : InverseEstimate K)
    (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) (hy : 1 ≤ -t) :
    ‖direct SeedAverage.ν s t‖ ≤ (2 * a) ^ 16 * K * s / (-t) ^ 8 := by
  have hs₀ : 0 < s := by linarith only [high_ge hs]
  have ht₀ : t < 0 := by linarith only [hy]
  have hr : 1 ≤ √(-t) := le_sqrt_of_sq_le (by simpa using hy)
  have hi := h.bound s hs t ht ht₀
  rw [min_eq_right hr, one_pow, mul_one] at hi
  have hj := hi.trans (div_le_self (mul_nonneg h.nonneg hs₀.le)
    (one_le_mul_of_one_le_of_one_le hr (physical_norm_ge hs ht)))
  rw [direct_real, SeedOptical.piece_eq, norm_mul]
  refine (mul_le_mul (beta_le_power false ht₀) hj (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem InverseEstimate.large (h : InverseEstimate K)
    (hs : exp 16 + 100 ≤ s) (ht : t ∈ Icc (4 - s) 0) (hy : 1 ≤ -t) :
    ‖direct SeedAverage.ν s t‖ ≤ (2 * a) ^ 16 * K * s / (-t) ^ 2 := by
  have hK := h.nonneg
  have hs₀ : 0 < s := by linarith only [high_ge hs]
  have ht₀ := zero_lt_one.trans_le hy
  exact (h.tail_power hs ht hy).trans (div_le_div_of_nonneg_left
    (by positivity) (pow_pos ht₀ 2) (pow_le_pow_right₀ hy (by norm_num)))

def totalCost (K : ℝ) : ℝ := max (9 * forwardCost) (max K ((2 * a) ^ 16 * K))

theorem totalCost_nonneg (K : ℝ) : 0 ≤ totalCost K :=
  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) forwardCost_nonneg).trans (le_max_left _ _)

theorem InverseEstimate.bounds (h : InverseEstimate K) (hs : exp 16 + 100 ≤ s) :
    SeedL1.Bounds (direct SeedAverage.ν s) s (totalCost K) := by
  have hs₀ : 0 < s := by linarith only [high_ge hs]
  have hL : 0 < log s := by linarith only [physical_log_ge hs]
  have h₀ : 9 * forwardCost ≤ totalCost K := le_max_left _ _
  have h₁ : K ≤ totalCost K := (le_max_left K _).trans (le_max_right _ _)
  have h₂ : (2 * a) ^ 16 * K ≤ totalCost K :=
    (le_max_right K _).trans (le_max_right _ _)
  refine SeedL1.Bounds.of_physical (high_ge hs) (totalCost_nonneg K)
    (continuousOn_direct (ν := SeedAverage.ν) SeedAverage.ae_mem s) ?_ ?_ ?_
  · intro t ht
    exact (direct_small hs ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ hs₀.le) (sq_nonneg _))
  · intro t ht hy
    exact (h.middle hs ht hy).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ hs₀.le) (by positivity))
  · intro t ht hy
    exact (h.large hs ht hy).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ hs₀.le) (sq_nonneg _))

/-- No asymptotic or spectral premise is needed for the chosen direct summand. -/
theorem exists_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, exp 16 + 100 ≤ s → SeedL1.Bounds (direct SeedAverage.ν s) s C := by
  obtain ⟨K, hK⟩ := exists_inverse
  exact ⟨totalCost K, totalCost_nonneg K, fun _ hs => hK.bounds hs⟩

end Froissart.SeedDirect
