module

public import Froissart.Scalar
public import Froissart.ScalarSum
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Analysis.Complex.Basic
public import ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.Definition

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Hölder realization of the small S-wave branch

The sum of the supremum and Hölder seminorms is the sum norm for the distance
`d(x,y)^μ`. This makes the Banach-algebra constants available on the actual
energy interval, with no loss of exponent or dependence on its length.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Set Metric PaperLib
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Any exponent strictly between zero and one, in particular the manuscript's 1/8. -/
abbrev HolderExponent := Ioo (0 : ℝ) 1

/-- The metric on the independent variable has distance `dist x y ^ μ`. -/
abbrev HolderDomain (μ : HolderExponent) (X : Type*) :=
  Snowflaking X μ.val μ.property.1 μ.property.2.le

/-- Bounded Hölder functions with their supremum plus optimal seminorm.
The target may itself be a space of bounded Hölder functions. -/
abbrev BoundedHolder (μ : HolderExponent) (X E : Type*) [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] :=
  LipschitzSum (HolderDomain μ X) E

namespace BoundedHolder

variable {μ : HolderExponent} {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Unwrap the metric change when evaluating on the original domain. -/
def value (f : BoundedHolder μ X E) (x : X) : E :=
  f (Snowflaking.toSnowflaking x)

theorem continuous_value (f : BoundedHolder μ X E) : Continuous (value f) :=
  f.continuous.comp Snowflaking.continuous_toSnowflaking

theorem norm_value_le (f : BoundedHolder μ X E) (x : X) : ‖value f x‖ ≤ ‖f‖ :=
  f.norm_apply_le_norm _

theorem dist_value_le (f : BoundedHolder μ X E) (x y : X) :
    dist (value f x) (value f y) ≤ ‖f‖ * dist x y ^ μ.val :=
  f.dist_apply_le_norm_mul_dist _ _

/-- Package pointwise bounds, with no compactness assumption on the domain. -/
def ofBounds (μ : HolderExponent) (f : X → E) {C K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ x, ‖f x‖ ≤ C) (hl : ∀ x y, dist (f x) (f y) ≤ K * dist x y ^ μ.val) :
    BoundedHolder μ X E where
  toFun x := f x.val
  isLipschitz' := Metric.isLipschitz_iff_exists_real.mpr ⟨K, hK, fun x y ↦ hl x.val y.val⟩
  bddAbove' := ⟨C, by rintro _ ⟨x, rfl⟩; exact hs x.val⟩

@[simp]
theorem value_ofBounds (μ : HolderExponent) (f : X → E) {C K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ x, ‖f x‖ ≤ C) (hl : ∀ x y, dist (f x) (f y) ≤ K * dist x y ^ μ.val) (x : X) :
    value (ofBounds μ f hK hs hl) x = f x := rfl

theorem norm_ofBounds_le (μ : HolderExponent) (f : X → E) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hs : ∀ x, ‖f x‖ ≤ C) (hl : ∀ x y, dist (f x) (f y) ≤ K * dist x y ^ μ.val) :
    ‖ofBounds μ f hK hs hl‖ ≤ C + K := by
  rw [LipschitzSum.norm_def]
  exact add_le_add ((LipschitzSum.supNorm_le_iff _ hC).mpr fun x ↦ hs x.val)
    ((LipschitzSum.lipConst_le_iff _ hK).mpr fun x y ↦ hl x.val y.val)

/-- A two-level Hölder norm controls rectangular increments, with both factors. -/
theorem mixed_increment {Z : Type*} [PseudoMetricSpace Z] {ν : HolderExponent}
    (f : BoundedHolder ν Z (BoundedHolder μ X E)) (z z' : Z) (x y : X) :
    ‖(value (value f z) x - value (value f z') x) -
      (value (value f z) y - value (value f z') y)‖ ≤
      ‖f‖ * dist z z' ^ ν.val * dist x y ^ μ.val := by
  have h := dist_value_le f z z'
  rw [dist_eq_norm] at h
  have hxy := dist_value_le (value f z - value f z') x y
  rw [dist_eq_norm] at hxy
  exact hxy.trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg dist_nonneg _))

end BoundedHolder

namespace Scalar

open BoundedHolder

/-- The energy band may extend beyond both 16 and the delayed threshold. -/
abbrev Band (H : ℝ) := Icc (4 : ℝ) H

abbrev Profile (μ : HolderExponent) (H : ℝ) := BoundedHolder μ (Band H) ℝ

/-- Phase-space square on the physical band. -/
def phaseSq (s : ℝ) : ℝ := (s - 4) / s

theorem phaseSq_bounds {s : ℝ} (hs : 4 ≤ s) : 0 ≤ phaseSq s ∧ phaseSq s ≤ 1 := by
  have hp : 0 < s := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hs) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

theorem phaseSq_dist {s t : ℝ} (hs : 4 ≤ s) (ht : 4 ≤ t) :
    dist (phaseSq s) (phaseSq t) ≤ dist s t := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have hd : 4 ≤ s * t := by nlinarith
  rw [Real.dist_eq, Real.dist_eq, phaseSq, phaseSq,
    show (s - 4) / s - (t - 4) / t = 4 / (s * t) * (s - t) by field_simp; ring,
    abs_mul, abs_of_pos (by positivity : 0 < 4 / (s * t))]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((div_le_iff₀ (by positivity : 0 < s * t)).mpr (by simpa))

theorem phaseSq_holder (μ : HolderExponent) {s t : ℝ} (hs : 4 ≤ s) (ht : 4 ≤ t) :
    dist (phaseSq s) (phaseSq t) ≤ dist s t ^ μ.val := by
  rcases le_total (dist s t) 1 with h|h
  · refine (phaseSq_dist hs ht).trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h μ.property.1.le μ.property.2.le
  · obtain ⟨hs₀, hs₁⟩ := phaseSq_bounds hs
    obtain ⟨ht₀, ht₁⟩ := phaseSq_bounds ht
    apply le_trans _ (Real.one_le_rpow h μ.property.1.le)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

def weight (μ : HolderExponent) (H : ℝ) : Profile μ H :=
  ofBounds μ (fun s : Band H ↦ phaseSq s.val) (C := 1) (K := 1) zero_le_one
    (fun s ↦ by
      obtain ⟨h₀,h₁⟩ := phaseSq_bounds s.property.1
      rwa [Real.norm_eq_abs, abs_of_nonneg h₀])
    (fun s t ↦ by rw [one_mul]; exact phaseSq_holder μ s.property.1 t.property.1)

theorem weight_norm_le (μ : HolderExponent) (H : ℝ) : ‖weight μ H‖ ≤ 2 := by
  unfold weight
  exact (norm_ofBounds_le _ _ zero_le_one _ _ _).trans_eq (by norm_num)

theorem weight_apply (μ : HolderExponent) {H : ℝ} (s : Band H) :
    value (weight μ H) s = (Real.sqrt ((s.val - 4) / s.val)) ^ 2 :=
  (Real.sq_sqrt (phaseSq_bounds s.property.1).1).symm

variable {μ : HolderExponent} {H : ℝ}
  {T : Profile μ H →L[ℝ] Profile μ H} {b d e : Profile μ H} {δ : ℝ}

/-- The square structure forces the total corrected absorption minus its reserve
to be pointwise nonnegative on the whole band. -/
theorem solve_nonneg (hb : ‖b - T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T (weight μ H))
    (s : Band H) : 0 ≤ value (solve hb he hδ) s := by
  rw [← lift_add hb he hδ, lift_eq hb he hδ]
  unfold value
  rw [LipschitzSum.add_apply, LipschitzSum.mul_apply, LipschitzSum.pow_apply, LipschitzSum.pow_apply]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (phaseSq_bounds s.property.1).1 (sq_nonneg _))

/-- Algebraic identity in the physical wave normalization, valid even where `v = 0`. -/
theorem defect {a : ℂ} {v X e W : ℝ} (hr : a.re = v * X) (hi : a.im = v ^ 2 * (e + W))
    (hW : W = X ^ 2 + v ^ 2 * (e + W) ^ 2) :
    a.im - ‖a‖ ^ 2 = v ^ 2 * e := by
  rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
  linear_combination v ^ 2 * hW

/-- Apply the solved equation to one physical S wave. The last two premises
specify the real and imaginary projections of the completed bank. -/
theorem lift_defect (hb : ‖b - T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T (weight μ H))
    (s : Band H) (a : ℂ)
    (hr : a.re = Real.sqrt ((s.val - 4) / s.val) * value (b + T (lift hb he hδ)) s)
    (hi : a.im = phaseSq s.val * value (e + (d + lift hb he hδ)) s) :
    a.im - ‖a‖ ^ 2 = phaseSq s.val * value e s := by
  have hwt : phaseSq s.val = (Real.sqrt ((s.val - 4) / s.val)) ^ 2 := weight_apply μ s
  rw [hwt] at hi ⊢
  apply defect (W := value (d + lift hb he hδ) s) hr hi
  have h := congrArg (fun f : Profile μ H ↦ value f s) (lift_eq hb he hδ)
  change value (d + lift hb he hδ) s =
    value (b + T (lift hb he hδ)) s ^ 2 + phaseSq s.val *
    (value e s + value (d + lift hb he hδ) s) ^ 2 at h
  rwa [hwt] at h

end Scalar

end Froissart
