module

public import Froissart.SeedGrowth
public import Froissart.SeedPhysicalLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary optical limit of the explicit component

The two other transfers give bounded errors. Dropping the secant changes
the forward formula by a term proportional to exp(H/2), which is small
enough for the existing optical theorem estimate.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedOptical

open SeedLog SeedSheet SeedTrajectory Real MeasureTheory Filter Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open scoped Topology

def mean (ν : Measure ℝ) := ∫ r, r ∂ν
def coefficient (ν : Measure ℝ) :=
  SeedForward.coefficient SeedTrajectory.deriv (mean ν) (L false 0).re
def forwardCost := a^16 * (2*g*powerCost) * exp (5/8*(10 + ‖L true 0‖))

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : ℝ}

theorem coefficient_pos (hν : Supported ν) : 0 < coefficient ν :=
  SeedForward.coefficient_pos SeedTrajectory.deriv_pos
    (zero_lt_one.trans_le (SeedForward.mean_mem hν).1) _

theorem coefficient_eq (ν : Measure ℝ) : coefficient ν =
    32 * π * SeedTrajectory.deriv * mean ν * (2 / (√21 + √20)) := by
  rw [coefficient,SeedForward.coefficient,exp_neg_L_zero]

theorem forward_log_gap (hs : 100 ≤ s) :
    ‖L true s - L true (4 - (s:ℂ))‖ ≤ 10 := by
  have h₁ : |‖(s : ℂ)‖ - s| ≤ 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), sub_self, abs_zero]
    norm_num
  have h₂ : |‖4 - (s : ℂ)‖ - s| ≤ 4 := by
    rw [show (4 : ℂ) - s = ((4 - s : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (show 4 - s ≤ 0 by linarith)]
    rw [abs_le]
    constructor <;> linarith
  have ha := abs_le.mp (L_re_error true _ h₁ (by linarith))
  have hb := abs_le.mp (L_re_error true _ h₂ (by linarith))
  have he : 2*(21+4)/s ≤ 1 := (div_le_one (by linarith : 0<s)).mpr (by linarith)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  have hr : |(L true s).re - (L true (4 - (s:ℂ))).re| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  refine (add_le_add hr ((abs_sub _ _).trans
    (add_le_add (L_im_le true _) (L_im_le true _)))).trans ?_
  linarith [Real.pi_le_four]

private theorem crossed1 (hν : Supported ν) (hs : 100 ≤ s) :
    ‖term ν .u .s .t (fun _ => true) (s,0)‖ ≤ forwardCost := by
  refine (piece_bound hν true _ _).trans ?_
  have hp := g_pos
  have hc := powerCost_pos
  unfold forwardCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (5:ℝ)/8)
  simp only [H,coordinate,sub_zero]
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (forward_log_gap hs) le_rfl)

private theorem crossed2 (hν : Supported ν) (hs : 100 ≤ s) :
    ‖term ν .s .t .u (fun _ => true) (s,0)‖ ≤ forwardCost := by
  refine (piece_bound hν true _ _).trans ?_
  have hp := g_pos
  have hc := powerCost_pos
  unfold forwardCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (5:ℝ)/8)
  simp only [H,coordinate,sub_zero]
  rw [add_comm,add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_sub_rev]
  exact forward_log_gap hs

theorem forward_main (ν : Measure ℝ) (hs : 4 ≤ s) :
    term ν .t .s .u (fun _ => true) (s,0) =
      -((SeedTrajectory.deriv:ℂ) * mean ν) * Complex.exp (H₀ s/2) * H₀ s ^ 2 := by
  have hu : (4-(s:ℂ)).re < 20 := by simp; linarith
  have ht : (0:ℂ).re < 20 := by simp
  simp only [term,H,coordinate,sub_zero,L_off true (Or.inl hu),L_off true (Or.inl ht),
    piece_eq,beta_zero,one_mul,SeedTrajectory.integral_zero,H₀,mean]

theorem forward_error (hν : Supported ν) (hs : exp 16 + 100 ≤ s) :
    ‖term ν .t .s .u (fun _ => true) (s,0) -
      SeedForward.principal SeedTrajectory.deriv (mean ν) (SeedForward.phase (H₀ s).re)‖ ≤
        s / 2 := by
  have hs₀ : 100 ≤ s := by linarith [exp_pos 16]
  have he : exp ((H₀ s).re/2) ≤ s := by
    simpa only [physicalh,physicalH_zero] using
      exp_physicalh_half_le hs (show (0:ℝ) ∈ Icc (4-s) 0 from ⟨by linarith,le_rfl⟩)
  have hm : mean ν ∈ Icc (1:ℝ) 2 := SeedForward.mean_mem hν
  have hd : SeedTrajectory.deriv ≤ g := by
    have ha : 1 ≤ √a := Real.le_sqrt_of_sq_le (by linarith [a_ge])
    exact (div_le_self (mul_nonneg g_pos.le base_pos.le) (by linarith : 1 ≤ 2*√a)).trans
      (mul_le_of_le_one_right g_pos.le base_le)
  have hh : SeedForward.phase (H₀ s).re = H₀ s := (H₀_phase (by linarith)).symm
  rw [forward_main ν (by linarith),hh,SeedForward.principal,mul_add,sub_add_cancel_left,
    norm_neg,norm_mul,norm_mul,norm_neg,norm_mul,norm_pow,Complex.norm_exp,Complex.div_ofNat_re,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg SeedTrajectory.deriv_pos.le,
    Real.norm_of_nonneg (zero_le_one.trans hm.1),Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul (mul_le_mul (mul_le_mul hd hm.2 (zero_le_one.trans hm.1) g_pos.le)
    he (exp_pos _).le (mul_nonneg g_pos.le (by norm_num))) (pow_le_pow_left₀ pi_pos.le
      Real.pi_le_four 2) (sq_nonneg _) (mul_nonneg (mul_nonneg g_pos.le (by norm_num)) (by linarith))).trans ?_
  norm_num [g]
  linarith

theorem optical_limit (hν : Supported ν) :
    Tendsto (fun s => crossSection (banks ν) s / (log s)^2) atTop (𝓝 (coefficient ν)) := by
  refine SeedForward.optical_limit (u := fun s => (H₀ s).re) H₀_limit ?_
  filter_upwards [eventually_ge_atTop (exp 16+100),eventually_ge_atTop (4*forwardCost)] with s hs hC
  have hs₀ : 100 ≤ s := by linarith [exp_pos 16]
  simp only [upperTrace,banks,Complex.ofReal_zero]
  rw [add_sub_right_comm,add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (forward_error hν hs) (crossed1 hν hs₀)))
    (crossed2 hν hs₀)).trans ?_)
  linarith

end Froissart.SeedOptical
