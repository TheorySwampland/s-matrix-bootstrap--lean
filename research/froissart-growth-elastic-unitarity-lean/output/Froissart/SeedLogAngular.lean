module

public import Froissart.SeedLog
public import Froissart.SeedLogAngularRoot
public import Froissart.SeedLogAngularClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive angular function for the unshifted logarithm

Normalize the sum of the two real roots by its value at the angular
center. Its deficit has a positive expansion and a bound strictly less
than one for each fixed q. After logarithmic closure the odd reflection
difference gives the two physical transfer terms in the required order.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.SeedLog

open Rate

variable {q s u : ℝ}

def rootScale (q : ℝ) := √(21 + q) + √(20 + q)

def rootLoss (q u : ℝ) := (rootScale q)⁻¹ *
  ((√(21 + q) - √(21 + q - q * u)) + (√(20 + q) - √(20 + q - q * u)))

theorem rootScale_pos (hq : 0 ≤ q) : 0 < rootScale q := by
  unfold rootScale
  positivity

theorem rootLoss_posLimit (hq : 0 ≤ q) :
    ∃ C : ℝ, C < 1 ∧ PosLimit C (rootLoss q) := by
  have hr := rootScale_pos hq
  have hp := (PosLimit.const (inv_pos.mpr hr).le).mul
    ((sqrtGap_posLimit (by norm_num : (0 : ℝ) < 21) hq).add
      (sqrtGap_posLimit (by norm_num : (0 : ℝ) < 20) hq))
  refine ⟨_, ?_, hp⟩
  rw [inv_mul_eq_div, div_lt_one hr, rootScale]
  linarith only [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 21), Real.sqrt_nonneg 20]

theorem rootLoss_abs_lt (hq : 0 ≤ q) (hu : u ∈ Icc (-1 : ℝ) 1) : |rootLoss q u| < 1 := by
  obtain ⟨_,hC,h⟩ := rootLoss_posLimit hq
  exact (h.bound hu).trans_lt hC

theorem L_re_rootLoss (hq : 0 ≤ q) (hu : u ∈ Icc (-1 : ℝ) 1) :
    (L false ((-q * (1 - u) : ℝ) : ℂ)).re =
      2 * (log (rootScale q / 2) + log (1 - rootLoss q u)) := by
  have hr := rootScale_pos hq
  have hx : -q * (1 - u) ≤ 20 :=
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sub_nonneg.mpr hu.2)).trans
      (by norm_num)
  have hp : 0 < 1 - rootLoss q u :=
    sub_pos.mpr ((le_abs_self _).trans_lt (rootLoss_abs_lt hq hu))
  have he : rootScale q / 2 * (1 - rootLoss q u) =
      (√(21 + q - q * u) + √(20 + q - q * u)) / 2 := by
    rw [div_mul_eq_mul_div, rootLoss, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne',
      one_mul, rootScale]
    ring
  rw [L_below false hx, Complex.ofReal_re,
    show 21 - -q * (1 - u) = 21 + q - q * u by ring,
    show 20 - -q * (1 - u) = 20 + q - q * u by ring, ← he,
    Real.log_mul (by positivity) hp.ne']

/-- The reflection is applied to -log(1-D). This accounts for the order
of the two transfers and the factor 2 from the definition of L. -/
theorem angular_difference (hq : 0 ≤ q) :
    ∃ C : ℝ, PosLimit C (fun u : ℝ =>
      (L false ((-q * (1 + u) : ℝ) : ℂ)).re -
      (L false ((-q * (1 - u) : ℝ) : ℂ)).re) := by
  obtain ⟨_,hC,h⟩ := rootLoss_posLimit hq
  have hp := (PosLimit.const (by norm_num : (0 : ℝ) ≤ 2)).mul (h.negLog hC).subReflected
  refine ⟨_, hp.congr ?_⟩
  intro u hu
  have hn : -u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have he := L_re_rootLoss hq hn
  rw [sub_neg_eq_add] at he
  dsimp only
  rw [he, L_re_rootLoss hq hu]
  ring

/-- A uniform amount can be removed from the constant angular term. -/
theorem angular_constant (hs : 23 ≤ s) : log 2 ≤ (L true s).re := by
  have h := (abs_le.mp (logArg_norm_sq true (s : ℂ))).1
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ s)] at h
  rw [L_re]
  exact Real.log_le_log (by norm_num) (by linarith)

theorem angular_posLimit_of_le {c : ℝ} (hc : c ≤ (L true s).re) (hq : 0 ≤ q) :
    ∃ C : ℝ, PosLimit C (fun u : ℝ =>
      (L true s).re + (L false ((-q * (1 + u) : ℝ) : ℂ)).re -
      (L false ((-q * (1 - u) : ℝ) : ℂ)).re - c) := by
  obtain ⟨_,hp⟩ := angular_difference hq
  refine ⟨_, ((PosLimit.const (sub_nonneg.mpr hc)).add hp).congr ?_⟩
  intro u _
  ring

/-- The physical angular function H_t after reserving log(2)/2. -/
theorem angular_posLimit (hs : 23 ≤ s) :
    ∃ C : ℝ, PosLimit C (fun u : ℝ =>
      (L true s).re + (L false ((-((s - 4) / 2) * (1 + u) : ℝ) : ℂ)).re -
      (L false ((-((s - 4) / 2) * (1 - u) : ℝ) : ℂ)).re - Real.log 2 / 2) := by
  have hc : log 2 / 2 ≤ (L true s).re := by
    linarith only [angular_constant hs, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact angular_posLimit_of_le hc (by linarith : 0 ≤ (s - 4) / 2)

end Froissart.SeedLog
