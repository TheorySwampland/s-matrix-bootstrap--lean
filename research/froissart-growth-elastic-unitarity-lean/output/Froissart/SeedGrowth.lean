module

public import Froissart.SeedOptical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global growth on every bank and the common holomorphic domain

A bound on the exponential divided difference gives room for the
two logarithmic factors. No angular or high-energy restriction enters
the polynomial estimate.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedOptical

open SeedSheet SeedTrajectory SeedLog Real MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

def headroom : ℝ := 1 / 10000
def powerCost : ℝ := 25000^2

theorem headroom_pos : 0 < headroom := by norm_num [headroom]
theorem powerCost_pos : 0 < powerCost := by norm_num [powerCost]

/-- A common allowance for all nearby parameters. This also serves the
transfer profile after the factor y^(2001/2000) is removed. -/
theorem absorb_log {r l : ℝ} (hr : 0 ≤ r) (hl : l ≤ 1/10000) (u : ℝ) :
    r^2 * exp (u+l*r) ≤ powerCost * exp (u+2*headroom*r) := by
  have h : r ≤ 25000 * exp (r/25000) := by
    linarith [add_one_le_exp (r/25000)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h 2) (exp_pos _).le).trans ?_
  rw [mul_pow,mul_assoc,powerCost, sq (exp _), ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    unfold headroom
    linarith only [hr, mul_le_mul_of_nonneg_right hl hr])) (by positivity)

def logCost : ℝ := 3 * (log 5 + (log 100 + π))
def envelope : ℝ := a^16 * (2*g*powerCost) * exp (5/8*logCost)

theorem envelope_pos : 0 < envelope := by
  have := a_pos
  have := powerCost_pos
  have := g_pos
  unfold envelope
  positivity

theorem coordinate_log (j : Channel) (b : Bank) (p : Point) :
    ‖L (b j) (coordinate j p)‖ ≤
      log (1+‖p.1‖+‖p.2‖) + log 5 + (log 100 + π) := by
  refine (L_norm_le _ _).trans ?_
  have hp : 0 < 1+‖p.1‖+‖p.2‖ := by positivity
  rw [← Real.log_mul hp.ne' (by norm_num)]
  exact add_le_add_left (log_le_log (by positivity)
    (by linarith [norm_coordinate_le j p,norm_nonneg p.1,norm_nonneg p.2])) _

theorem H_bound (i j k : Channel) (b : Bank) (p : Point) :
    ‖H i j k b p‖ ≤ 3*log (1+‖p.1‖+‖p.2‖) + logCost := by
  rw [H]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (coordinate_log j b p) (coordinate_log k b p)))
    (coordinate_log i b p)).trans_eq ?_)
  unfold logCost
  ring

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem piece_bound (hν : Supported ν) (b : Bool) (z H : ℂ) :
    ‖piece ν b z H‖ ≤ a^16 * (2*g*powerCost) * exp (5/8*‖H‖) := by
  have hp := g_pos
  have hc := powerCost_pos
  rw [piece_eq,norm_mul]
  refine (mul_le_mul (beta_bound b z) (integral_norm hν b z H) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [mul_assoc (2*g),mul_assoc (a^16) (2*g*powerCost),mul_assoc (2*g)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (absorb_log (norm_nonneg H) (by norm_num [g] : 2*g ≤ 1/10000) (H.re/2)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply exp_le_exp.mpr
  unfold headroom
  linarith [Complex.re_le_norm H,norm_nonneg H]

theorem term_growth (hν : Supported ν) (i j k : Channel) (b : Bank) (p : Point) :
    ‖term ν i j k b p‖ ≤ envelope * (1+‖p.1‖+‖p.2‖)^Model.order := by
  refine (piece_bound hν (b i) (coordinate i p) (H i j k b p)).trans ?_
  have hs : 1 ≤ 1+‖p.1‖+‖p.2‖ := by linarith [norm_nonneg p.1,norm_nonneg p.2]
  have hl := log_nonneg hs
  have hg := g_pos
  have hc := powerCost_pos
  rw [envelope,mul_assoc _ (exp _),rpow_def_of_pos (zero_lt_one.trans_le hs),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have he : Model.order = 63/32 := by norm_num [Model.order,Model.ν,Rate.chartOrder]
  rw [he]
  linarith only [H_bound i j k b p,hl]

theorem growth (hν : Supported ν) (b : Bank) (p : Point) :
    ‖banks ν b p‖ ≤ 3 * envelope * (1+‖p.1‖+‖p.2‖)^Model.order := by
  rw [banks]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (term_growth hν .t .s .u b p)
      (term_growth hν .u .s .t b p))) (term_growth hν .s .t .u b p)).trans_eq ?_)
  ring

/-- The same explicit integral and its eight labelled traces meet every
analytic requirement, including the compact estimates at intersections. -/
theorem amplitude (hν : Supported ν) : Amplitude Model.order (A ν) (banks ν) := by
  have ht := domain_subset_delayed (by norm_num : (4:ℝ) ≤ 19)
  refine ⟨⟨(extension hν).mono ht,fun _ hp => hermitian ν (ht hp),
    ⟨3*envelope,mul_nonneg (by norm_num) envelope_pos.le,fun p _ => growth hν lower p⟩,
    boundary hν⟩,fun p _ => crossing ν p⟩

end Froissart.SeedOptical
