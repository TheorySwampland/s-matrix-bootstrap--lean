module

public import Froissart.SeedNeighborhood
public import Froissart.SeedGrowth
public import Froissart.SeedWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform energy envelope and Schwarz estimate for the optical kernel

Halving the argument of the logarithm absorption bound gives the
required energy exponent while retaining the quadratic coordinate decay.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedNeighborhood

open SeedSheet SeedTrajectory SeedOptical MeasureTheory Set Metric

variable {b : Bool} {v s z H J : ℂ} {r y : ℝ} {p : Triple}

theorem primitive_le (hs : dist s (S b v) ≤ 1 / 4) (hz : dist z v ≤ 1 / 4)
    (H : ℂ) (hr : r ∈ Icc (1 : ℝ) 2) :
    ‖primitive s z H r‖ ≤ 20 * g * ‖H‖ ^ 2 * Real.exp (H.re / 2 + 10 * g * ‖H‖) := by
  have hg := g_pos
  have hp := param_scale H hr
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity : 0 ≤ 10 * g)
  have h₂ := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 10 * g))
  have hd := (expDiv_le hs hz ((r : ℂ) * H / 2)).trans
    (mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity))
  rw [primitive, norm_mul, norm_mul, norm_neg, Complex.norm_exp, Complex.div_ofNat_re]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  rw [Real.exp_add, mul_comm ‖H‖ (10 * g)]
  ring

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem integral_le (hν : Supported ν) (hs : dist s (S b v) ≤ 1 / 4)
    (hz : dist z v ≤ 1 / 4) (H : ℂ) :
    ‖SeedTrajectory.integral ν (s, z, H)‖ ≤
      20 * g * ‖H‖ ^ 2 * Real.exp (H.re / 2 + 10 * g * ‖H‖) := by
  have hi : ∀ᵐ r ∂ν, ‖integrand (s, z, H) r‖ ≤
      20 * g * ‖H‖ ^ 2 * Real.exp (H.re / 2 + 10 * g * ‖H‖) :=
    hν.mono fun _ hr => primitive_le hs hz H hr
  simpa only [SeedTrajectory.integral, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hi

theorem kernel_norm (hν : Supported ν) (hs : dist s (S b v) ≤ 1 / 4)
    (hz : dist z v ≤ 1 / 4) (H : ℂ) :
    ‖kernel ν (s, z, H)‖ ≤ K / (1 + ‖v‖) ^ 2 *
      (20 * g * ‖H‖ ^ 2 * Real.exp (H.re / 2 + 10 * g * ‖H‖)) := by
  have hk := K_pos
  rw [kernel, norm_mul]
  exact mul_le_mul (damp_le hs) (integral_le hν hs hz H) (norm_nonneg _) (by positivity)

/-- Apply the existing absorption lemma to r/2 and double its linear
coefficient. This replaces 2 * headroom by headroom in the exponent. -/
theorem absorb_half (hr : 0 ≤ r) (u : ℝ) :
    r ^ 2 * Real.exp (u + 10 * g * r) ≤
      4 * powerCost * Real.exp (u + headroom * r) := by
  have h := absorb_log (show 0 ≤ r / 2 by positivity)
    (by norm_num [g] : 20 * g ≤ 1 / 10000) u
  rw [show 20 * g * (r / 2) = 10 * g * r by ring,
    show 2 * headroom * (r / 2) = headroom * r by ring] at h
  calc
    _ = 4 * ((r / 2) ^ 2 * Real.exp (u + 10 * g * r)) := by ring
    _ ≤ 4 * (powerCost * Real.exp (u + headroom * r)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

theorem exp_budget (hy : 4 ≤ y) (hr : H.re ≤ 2 * Real.log y + 10)
    (hn : ‖H‖ ≤ 3 * Real.log y + 24) (hj : dist J H ≤ 1 / 4) :
    Real.exp (J.re / 2 + headroom * ‖J‖) ≤ Real.exp 6 * y ^ SeedWeight.budget := by
  have hy₀ : 0 < y := by linarith only [hy]
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  rw [dist_eq_norm] at hj
  have hr' := (Complex.re_le_norm _).trans hj
  rw [Complex.sub_re] at hr'
  have hn' := (norm_sub_norm_le J H).trans hj
  rw [Real.rpow_def_of_pos hy₀, ← Real.exp_add, Real.exp_le_exp]
  unfold headroom SeedWeight.budget
  linarith only [hl, hr, hn, hr', hn']

def boundCost : ℝ := K * (80 * g * powerCost) * Real.exp 6

theorem boundCost_pos : 0 < boundCost := by
  have hk := K_pos
  have hg := g_pos
  have hc := powerCost_pos
  unfold boundCost
  positivity

/-- Twice the norm bound divided by the radius. -/
def C : ℝ := 8 * boundCost

theorem C_pos : 0 < C := mul_pos (by norm_num) boundCost_pos

theorem coordinates (hp : dist p (S b v, v, H) ≤ 1 / 4) :
    dist p.1 (S b v) ≤ 1 / 4 ∧ dist p.2.1 v ≤ 1 / 4 ∧ dist p.2.2 H ≤ 1 / 4 := by
  simpa only [Prod.dist_eq, max_le_iff] using hp

theorem ball_regular (b : Bool) (v H : ℂ) :
    ball (S b v, v, H) (1 / 4) ⊆ regular :=
  fun _ hp => s_ne (coordinates (mem_ball.mp hp).le).1

theorem kernel_bound (hν : Supported ν) (hy : 4 ≤ y) (hr : H.re ≤ 2 * Real.log y + 10)
    (hn : ‖H‖ ≤ 3 * Real.log y + 24) (hp : dist p (S b v, v, H) ≤ 1 / 4) :
    ‖kernel ν p‖ ≤ boundCost * y ^ SeedWeight.budget / (1 + ‖v‖) ^ 2 := by
  obtain ⟨hs, hz, hj⟩ := coordinates hp
  have hk := K_pos
  have hg := g_pos
  have hc := powerCost_pos
  have he := (absorb_half (norm_nonneg p.2.2) (p.2.2.re / 2)).trans
    (mul_le_mul_of_nonneg_left (exp_budget hy hr hn hj) (by positivity))
  refine (kernel_norm hν hs hz p.2.2).trans ?_
  rw [mul_assoc (20 * g)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 20 * g))
    (by positivity : 0 ≤ K / (1 + ‖v‖) ^ 2)).trans_eq ?_
  unfold boundCost
  ring

theorem kernel_le (hν : Supported ν) (hy : 4 ≤ y) (hr : H.re ≤ 2 * Real.log y + 10)
    (hn : ‖H‖ ≤ 3 * Real.log y + 24) (hp : dist p (S b v, v, H) ≤ 1 / 4) :
    ‖kernel ν p‖ ≤ C * y ^ SeedWeight.budget / (1 + ‖v‖) ^ 2 := by
  have hc : boundCost ≤ C := by unfold C; linarith only [boundCost_pos]
  exact (kernel_bound hν hy hr hn hp).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith only [hy]) _)) (sq_nonneg _))

theorem kernel_dist_le (hν : Supported ν) (hy : 4 ≤ y) (hr : H.re ≤ 2 * Real.log y + 10)
    (hn : ‖H‖ ≤ 3 * Real.log y + 24) (hp : dist p (S b v, v, H) < 1 / 4) :
    dist (kernel ν p) (kernel ν (S b v, v, H)) ≤
      C * y ^ SeedWeight.budget / (1 + ‖v‖) ^ 2 * dist p (S b v, v, H) := by
  let M := boundCost * y ^ SeedWeight.budget / (1 + ‖v‖) ^ 2
  have h₀ : ‖kernel ν (S b v, v, H)‖ ≤ M :=
    kernel_bound (p := (S b v, v, H)) (b := b) (v := v) hν hy hr hn (by rw [dist_self]; norm_num)
  have hm : MapsTo (kernel ν) (ball (S b v, v, H) (1 / 4))
      (closedBall (kernel ν (S b v, v, H)) (2 * M)) := by
    intro t ht
    apply mem_closedBall.mpr
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add
      (kernel_bound hν hy hr hn (mem_ball.mp ht).le) h₀)
  have hd := (kernel_diff hν).mono (ball_regular b v H)
  refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm (mem_ball.mpr hp)).trans_eq ?_
  unfold C M
  ring

end Froissart.SeedNeighborhood
