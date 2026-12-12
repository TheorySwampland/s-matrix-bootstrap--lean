module

public import Froissart.SeedEllipseLog
public import Froissart.SeedForward
public import Froissart.BoundaryParametric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holomorphy and uniform decay of the crossed optical term

At fixed energy the two trajectory arguments vary only with the integration
parameter. Their essential ranges lie in the closed complex disk of radius
one half. This gives uniform control of the secant factors in the intercept
derivative and permits a holomorphic integral in the logarithm H.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedEllipse

open Real Set Metric Filter MeasureTheory
open scoped Topology
open SeedForward (gammaSlope numerator sine denominator)

/-- The first zeros of the denominator are at ±1. -/
theorem denominator_ne {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : denominator v ≠ 0 := by
  intro h
  unfold denominator at h
  obtain ⟨j, hj⟩ := Complex.cos_eq_zero_iff.mp h
  have hπ : (π : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
  rw [mul_div_assoc] at hj
  have he : v = 2 * (j : ℂ) + 1 := mul_right_cancel₀ hπ hj
  have hre : v.re = 2 * (j : ℝ) + 1 := by rw [he]; simp
  have hl := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
  rcases le_or_gt (0 : ℤ) j with hj' | hj'
  · have hj₀ : (0 : ℝ) ≤ j := by exact_mod_cast hj'
    linarith only [hl.2, hre, hj₀]
  · have hj₀ : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith only [hl.1, hre, hj₀]

private def slopeA (v : ℂ) : ℂ := -(denominator v / 2) / denominator v ^ 2

private def slopeB (v : ℂ) : ℂ := -(sine v * ((π : ℂ) / 2)) / denominator v ^ 2

private theorem slope_factor (H v : ℂ) :
    gammaSlope H v = numerator H v * (H * slopeA v + slopeB v) := by
  unfold gammaSlope slopeA slopeB
  ring

private theorem coefficient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → ‖slopeA v‖ ≤ C ∧ ‖slopeB v‖ ≤ C := by
  let S := closedBall (0 : ℂ) (1 / 2)
  have hd : Continuous denominator := by unfold denominator; fun_prop
  have hn (v : ℂ) (hv : v ∈ S) : denominator v ^ 2 ≠ 0 :=
    pow_ne_zero _ (denominator_ne (by simpa only [S, mem_closedBall, dist_zero_right] using hv))
  have ha : ContinuousOn slopeA S :=
    (hd.div_const 2).neg.continuousOn.div (hd.pow 2).continuousOn hn
  have hb : ContinuousOn slopeB S :=
    (show Continuous (fun v => -(sine v * ((π : ℂ) / 2))) by
      unfold sine; fun_prop).continuousOn.div (hd.pow 2).continuousOn hn
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (ha.prodMk hb)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro v hv
  have hh := (hC v (by simpa only [S, mem_closedBall, dist_zero_right] using hv)).trans
    (le_max_left C 0)
  exact ⟨(norm_fst_le (slopeA v, slopeB v)).trans hh,
    (norm_snd_le (slopeA v, slopeB v)).trans hh⟩

/-- A single envelope in the complex H plane, independent of the trajectory. -/
theorem exists_slope_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H v : ℂ, ‖v‖ ≤ 1 / 2 →
      ‖gammaSlope H v‖ ≤ C * exp (2 * ‖H‖) := by
  obtain ⟨C, hC, hc⟩ := coefficient_bound
  refine ⟨C, hC, ?_⟩
  intro H v hv
  have hn : ‖numerator H v‖ ≤ exp ‖H‖ := by
    rw [numerator, Complex.norm_exp]
    apply exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_div, Complex.norm_ofNat]
    have h₁ : ‖(1 : ℂ) + v‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    linarith only [mul_le_mul_of_nonneg_right h₁ (norm_nonneg H)]
  obtain ⟨ha, hb⟩ := hc v hv
  have hl : ‖H * slopeA v + slopeB v‖ ≤ C * exp ‖H‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc
      _ ≤ ‖H‖ * C + C := add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) hb
      _ = C * (‖H‖ + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hC
  rw [slope_factor, norm_mul]
  refine (mul_le_mul hn hl (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [two_mul, exp_add]
  ring

/-- A scalar kernel with an exponential bound on the trajectory disk. -/
structure Slope where
  eval : ℂ → ℂ → ℂ
  measurable : ∀ H, Measurable (eval H)
  entire : ∀ v, Differentiable ℂ (fun H => eval H v)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ H v : ℂ, ‖v‖ ≤ 1 / 2 →
    ‖eval H v‖ ≤ C * exp (2 * ‖H‖)

/-- The intercept derivative of the secant kernel from the manuscript. -/
def secant : Slope where
  eval := gammaSlope
  measurable := by
    intro H
    unfold gammaSlope numerator denominator sine
    fun_prop
  entire := by
    intro v
    simp_rw [slope_factor]
    unfold numerator
    fun_prop
  bound := exists_slope_bound

/-- The intercept derivative without the secant factor. Its sector
estimate requires separate proof. -/
def plain : Slope where
  eval H v := -(H / 2) * numerator H v
  measurable := by intro H; unfold numerator; fun_prop
  entire := by intro v; unfold numerator; fun_prop
  bound := by
    refine ⟨1, zero_le_one, ?_⟩
    intro H v hv
    have h₁ : ‖(1 : ℂ) + v‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hn : ‖numerator H v‖ ≤ exp ‖H‖ := by
      rw [numerator, Complex.norm_exp]
      apply exp_le_exp.mpr
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      linarith only [mul_le_mul_of_nonneg_right h₁ (norm_nonneg H)]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, one_mul, two_mul, exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp ‖H‖,norm_nonneg H]) hn
      (norm_nonneg _) (exp_pos _).le

/-- Both signs of the trajectory will be treated by the same interface.
Only an almost-everywhere bound is needed. -/
structure Parameter (ν : Measure ℝ) (u : ℝ → ℂ) : Prop where
  measurable : AEMeasurable u ν
  bound : ∀ᵐ a ∂ν, ‖u a‖ ≤ 1 / 2

variable {ν : Measure ℝ} {u v : ℝ → ℂ}

theorem Parameter.scale (hs : ∀ᵐ a ∂ν, a ∈ Icc (1 : ℝ) 2)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : Parameter ν (fun a => (a : ℂ) * z) := by
  refine ⟨(show Continuous (fun a : ℝ => (a : ℂ) * z) by fun_prop).measurable.aemeasurable, ?_⟩
  filter_upwards [hs] with a ha
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ha.1] : 0 ≤ a)]
  exact (mul_le_mul ha.2 hz (norm_nonneg _) (by norm_num)).trans (by norm_num)

variable (f : Slope)

/-- Difference of the two intercept derivatives averaged against the same measure. -/
def averageSlope (ν : Measure ℝ) (u v : ℝ → ℂ) (H : ℂ) : ℂ :=
  ∫ a, f.eval H (u a) - f.eval H (v a) ∂ν

private theorem slope_measurable (hu : Parameter ν u) (hv : Parameter ν v) (H : ℂ) :
    AEStronglyMeasurable (fun a => f.eval H (u a) - f.eval H (v a)) ν := by
  have hm := f.measurable H
  exact (hm.comp_aemeasurable hu.measurable).aestronglyMeasurable.sub
    (hm.comp_aemeasurable hv.measurable).aestronglyMeasurable

private theorem diff_bound {C : ℝ}
    (hc : ∀ H z : ℂ, ‖z‖ ≤ 1 / 2 → ‖f.eval H z‖ ≤ C * exp (2 * ‖H‖))
    (H : ℂ) {a b : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2) :
    ‖f.eval H a - f.eval H b‖ ≤ 2 * C * exp (2 * ‖H‖) :=
  (norm_sub_le _ _).trans ((add_le_add (hc H a ha) (hc H b hb)).trans_eq (by ring))

theorem slope_integrable [IsFiniteMeasure ν] (hu : Parameter ν u) (hv : Parameter ν v)
    (H : ℂ) : Integrable (fun a => f.eval H (u a) - f.eval H (v a)) ν := by
  obtain ⟨C, _, hc⟩ := f.bound
  refine (integrable_const (2 * C * exp (2 * ‖H‖))).mono' (slope_measurable f hu hv H) ?_
  filter_upwards [hu.bound, hv.bound] with a ha hb using diff_bound f hc H ha hb

/-- The averaged difference is entire in H. This allows energy-dependent
trajectory values without any continuity assumption in the energy variable. -/
theorem averageSlope_entire [IsFiniteMeasure ν] (hu : Parameter ν u) (hv : Parameter ν v) :
    AnalyticOnNhd ℂ (averageSlope f ν u v) univ := by
  suffices DifferentiableOn ℂ (averageSlope f ν u v) univ from this.analyticOnNhd isOpen_univ
  refine Complex.differentiableOn_integral_of_locally_dominated (μ := ν)
    (Φ := fun H a => f.eval H (u a) - f.eval H (v a)) isOpen_univ
    (fun H _ => slope_measurable f hu hv H) ?_ ?_
  · exact ae_of_all _ fun a =>
      ((f.entire (u a)).sub (f.entire (v a))).differentiableOn
  obtain ⟨C, hC, hc⟩ := f.bound
  intro H _
  refine ⟨closedBall H 1, closedBall_mem_nhds H zero_lt_one,
    fun _ => 2 * C * exp (2 * (1 + ‖H‖)), integrable_const _, ?_⟩
  filter_upwards [hu.bound, hv.bound] with a ha hb
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  exact (diff_bound f hc z ha hb).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hz, norm_sub_norm_le z H])) (by positivity))

/-- The complete crossed term at a single energy. The factor 2 precedes
the probability integral and the divided difference uses the real root. -/
def crossed (ν : Measure ℝ) (u v : ℝ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  beta s * 2 * averageSlope f ν u v (crossedH s z) / (↑(√s) : ℂ)

theorem crossed_reflect (ν : Measure ℝ) (u v : ℝ → ℂ) (s : ℝ) (z : ℂ) :
    crossed f ν u v s (4 - (s : ℂ) - z) = crossed f ν u v s z := by
  unfold crossed
  rw [crossedH_reflect]

theorem crossed_analytic [IsFiniteMeasure ν] (hu : Parameter ν u) (hv : Parameter ν v)
    (s : ℝ) : AnalyticOnNhd ℂ (crossed f ν u v s) (transferStrip s 19) := by
  intro z hz
  have h := averageSlope_entire f hu hv _ (mem_univ (crossedH s z))
  unfold crossed
  exact ((analyticAt_const (v := beta s * 2)).mul (h.comp (crossedH_analytic s z hz))).div_const

/-- The bound holds simultaneously for all pairs of measurable parameters.
It leaves three extra inverse powers of s beyond the contour requirement. -/
theorem exists_crossed_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u v : ℝ → ℂ}, Parameter ν u → Parameter ν v →
      ∀ s : ℝ, 19 ≤ s → ∀ θ : ℝ,
        ‖crossed f ν u v s (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K / s ^ 6 := by
  obtain ⟨C, hC, hc⟩ := f.bound
  refine ⟨(2 * √19) ^ 16 * 2 * (2 * C) * exp (2 * logCost), by positivity, ?_⟩
  intro u v hu hv s hs θ
  have hs₀ : 0 < s := by linarith
  let H := crossedH s (ellipseTransfer s (ellipseScale s vertex) θ)
  have he : ∀ᵐ a ∂ν, ‖f.eval H (u a) - f.eval H (v a)‖ ≤ 2 * C * exp (2 * ‖H‖) := by
    filter_upwards [hu.bound, hv.bound] with a ha hb using diff_bound f hc H ha hb
  have hi : ‖averageSlope f ν u v H‖ ≤ 2 * C * exp (2 * ‖H‖) := by
    simpa only [averageSlope, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const he
  have hI := hi.trans (mul_le_mul_of_nonneg_left
    (crossedH_exp (by linarith : 35 / 2 ≤ s) θ) (by positivity))
  have hd : 1 ≤ √s := le_sqrt_of_sq_le (by linarith)
  rw [crossed, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), beta_norm hs]
  refine (div_le_self (by positivity) hd).trans ?_
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  field_simp <;> ring

end Froissart.SeedEllipse
