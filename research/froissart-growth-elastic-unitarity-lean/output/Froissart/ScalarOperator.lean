module

public import Froissart.BoundaryLift
public import Froissart.CauchyJump
public import Froissart.ScalarHolder
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact extension of a scalar source

For a core interval `[4,H]` the extension is constant past H followed by a
linear cutoff reaching zero at H+1/4. Multiplication by the phase-space
square root makes the extension by zero through 4 Hölder as well. All bounds
use the same exponent as the input and are linear in the input norm.
-/

@[expose] public section

noncomputable section

namespace Froissart.Scalar
open BoundedHolder Set MeasureTheory

/-- Data for an S-wave correction extending through H. -/
structure Window where
  H : ℝ
  hH : 4 ≤ H
  μ : HolderExponent
  half : μ.val ≤ 1 / 2

namespace Window

/-- The parameters in the assembled construction. -/
def standard : Window := ⟨35 / 2, by norm_num, ⟨1 / 8, by constructor <;> norm_num⟩, by norm_num⟩

variable (D : Window)

abbrev Data := Profile D.μ D.H

def stop : ℝ := D.H + 1 / 4

theorem stop_le (D : Window) : D.H < D.stop := by unfold stop; linarith

theorem stop_standard : standard.stop < 18 := by norm_num [standard, stop]

/-- Physical phase-space factor extended by zero below threshold. -/
def speed (x : ℝ) := Real.sqrt (phaseSq (max x 4))

theorem speed_of_le {x : ℝ} (hx : x ≤ 4) : speed x = 0 := by
  simp [speed, max_eq_right hx, phaseSq]

theorem speed_of_ge {x : ℝ} (hx : 4 ≤ x) : speed x = Real.sqrt ((x - 4) / x) := by
  rw [speed, max_eq_left hx, phaseSq]

theorem speed_bounds (x : ℝ) : 0 ≤ speed x ∧ speed x ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (phaseSq_bounds (le_max_right x 4)).2⟩

private theorem speed_square_dist (x y : ℝ) : dist (speed x) (speed y) ^ 2 ≤ dist x y := by
  have hsq (t : ℝ) : speed t ^ 2 = phaseSq (max t 4) :=
    Real.sq_sqrt (phaseSq_bounds (le_max_right t 4)).1
  have h := phaseSq_dist (le_max_right x 4) (le_max_right y 4)
  rw [← hsq, ← hsq, Real.dist_eq, Real.dist_eq] at h
  have hp := h.trans (abs_max_sub_max_le_abs x y 4)
  rw [Real.dist_eq, Real.dist_eq, sq_abs]
  obtain ⟨hx, -⟩ := speed_bounds x
  obtain ⟨hy, -⟩ := speed_bounds y
  rcases le_total (speed x) (speed y) with hxy | hyx
  · nlinarith [(neg_le_abs _).trans hp]
  · nlinarith [(le_abs_self _).trans hp]

theorem speed_holder (x y : ℝ) : dist (speed x) (speed y) ≤ dist x y ^ D.μ.val := by
  rcases le_total (dist x y) 1 with h|h
  · have hs := Real.sqrt_le_sqrt (speed_square_dist x y)
    rw [Real.sqrt_sq dist_nonneg, Real.sqrt_eq_rpow] at hs
    exact hs.trans (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h D.μ.property.1.le D.half)
  · obtain ⟨hx₀,hx₁⟩ := speed_bounds x
    obtain ⟨hy₀,hy₁⟩ := speed_bounds y
    refine le_trans ?_ (Real.one_le_rpow h D.μ.property.1.le)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

/-- Linear cutoff, equal to one throughout the core interval. -/
def cutoff (x : ℝ) := max (min (4 * (D.stop - x)) 1) 0

theorem cutoff_bounds (x : ℝ) : 0 ≤ D.cutoff x ∧ D.cutoff x ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

theorem cutoff_one {x : ℝ} (hx : x ≤ D.H) : D.cutoff x = 1 := by
  rw [cutoff, min_eq_right (by unfold stop; linarith), max_eq_left zero_le_one]

theorem cutoff_zero {x : ℝ} (hx : D.stop ≤ x) : D.cutoff x = 0 :=
  max_eq_right ((min_le_left _ _).trans (by linarith))

theorem cutoff_holder (x y : ℝ) : dist (D.cutoff x) (D.cutoff y) ≤ 4 * dist x y ^ D.μ.val := by
  rcases le_total (dist x y) 1 with h|h
  · have hxy : dist x y ≤ dist x y ^ D.μ.val := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        dist_nonneg h D.μ.property.1.le D.μ.property.2.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hxy (by norm_num : (0 : ℝ) ≤ 4))
    rw [Real.dist_eq, Real.dist_eq]
    unfold cutoff
    refine (abs_max_sub_max_le_abs _ _ _).trans
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
    · rw [show 4 * (D.stop - x) - 4 * (D.stop - y) = -(4 * (x - y)) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    · rw [sub_self, abs_zero]
      positivity
  · have h1 := Real.one_le_rpow h D.μ.property.1.le
    obtain ⟨hx₀,hx₁⟩ := D.cutoff_bounds x
    obtain ⟨hy₀,hy₁⟩ := D.cutoff_bounds y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

def speedProfile : BoundedHolder D.μ ℝ ℝ :=
  ofBounds D.μ speed (C := 1) (K := 1) zero_le_one
    (fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (speed_bounds x).1]; exact (speed_bounds x).2)
    (fun x y ↦ by rw [one_mul]; exact D.speed_holder x y)

def cutoffProfile : BoundedHolder D.μ ℝ ℝ :=
  ofBounds D.μ D.cutoff (C := 1) (K := 4) (by norm_num)
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (D.cutoff_bounds x).1]
      exact (D.cutoff_bounds x).2)
    D.cutoff_holder

def extension (Z : D.Data) : BoundedHolder D.μ ℝ ℝ :=
  ofBounds D.μ (fun x ↦ value Z (projIcc 4 D.H D.hH x)) (C := ‖Z‖) (K := ‖Z‖)
    (norm_nonneg _) (fun _ ↦ norm_value_le _ _)
    (fun x y ↦ (dist_value_le Z _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (by simpa using (LipschitzWith.projIcc D.hH).dist_le_mul x y)
        D.μ.property.1.le) (norm_nonneg _)))

/-- The real spectral density including the Cauchy normalization. -/
def realDensity (Z : D.Data) : BoundedHolder D.μ ℝ ℝ :=
  (2 / Real.pi : ℝ) • (D.speedProfile * D.cutoffProfile * D.extension Z)

theorem norm_realDensity (Z : D.Data) : ‖D.realDensity Z‖ ≤ 20 * ‖Z‖ := by
  have hs : ‖D.speedProfile‖ ≤ 2 := by
    unfold speedProfile
    exact (norm_ofBounds_le _ _ zero_le_one _ _ _).trans_eq (by norm_num)
  have hc : ‖D.cutoffProfile‖ ≤ 5 := by
    unfold cutoffProfile
    exact (norm_ofBounds_le _ _ zero_le_one _ _ _).trans_eq (by norm_num)
  have hZ : ‖D.extension Z‖ ≤ 2 * ‖Z‖ := by
    unfold extension
    exact (norm_ofBounds_le _ _ (norm_nonneg _) _ _ _).trans_eq (two_mul _).symm
  have hπ : ‖(2 / Real.pi : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  rw [realDensity, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hπ).trans ((norm_mul_le _ _).trans ?_)
  exact (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hs hc (norm_nonneg _) (by norm_num)))
    hZ (norm_nonneg _) (by norm_num)).trans_eq (by ring)

def density (Z : D.Data) (x : ℝ) : ℂ := Complex.ofReal (value (D.realDensity Z) x)

theorem density_eq (Z : D.Data) (x : ℝ) :
    D.density Z x = (↑(2 / Real.pi * (speed x * D.cutoff x *
      value Z (projIcc 4 D.H D.hH x))) : ℂ) := rfl

theorem density_real (Z : D.Data) (x : ℝ) : star (D.density Z x) = D.density Z x := by
  simp [density]

theorem density_on (Z : D.Data) (x : Band D.H) :
    D.density Z x = (↑(2 / Real.pi * (Real.sqrt ((x.val - 4) / x.val) * value Z x)) : ℂ) := by
  rw [density_eq, D.cutoff_one x.property.2, mul_one, projIcc_of_mem _ x.property,
    speed_of_ge x.property.1]

theorem density_add (Z Y : D.Data) : D.density (Z + Y) = D.density Z + D.density Y := by
  ext x
  simp [density_eq, value, mul_add]

theorem density_smul (Z : D.Data) (c : ℝ) : D.density (c • Z) = c • D.density Z := by
  funext x
  simp [density_eq, value, Algebra.smul_def]
  ring

theorem density_norm (Z : D.Data) (x : ℝ) : ‖D.density Z x‖ ≤ 20 * ‖Z‖ := by
  rw [density, Complex.norm_real]
  exact (norm_value_le (D.realDensity Z) x).trans (D.norm_realDensity Z)

theorem density_holder (Z : D.Data) (x y : ℝ) :
    dist (D.density Z x) (D.density Z y) ≤ (20 * ‖Z‖) * dist x y ^ D.μ.val := by
  unfold density
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
  exact (dist_value_le (D.realDensity Z) x y).trans (mul_le_mul_of_nonneg_right (D.norm_realDensity Z)
    (Real.rpow_nonneg dist_nonneg _))

theorem density_continuous (Z : D.Data) : Continuous (D.density Z) :=
  Complex.continuous_ofReal.comp (continuous_value (D.realDensity Z))

theorem density_vanish (Z : D.Data) (x : ℝ) (hx : x ∉ Icc 4 D.stop) : D.density Z x = 0 := by
  rw [density_eq]
  rcases not_and_or.mp hx with h|h
  · simp [speed_of_le (not_le.mp h).le]
  · simp [D.cutoff_zero (not_le.mp h).le]

theorem density_support (Z : D.Data) : tsupport (D.density Z) ⊆ Icc 4 D.stop := by
  refine closure_minimal (fun x hx ↦ Classical.byContradiction fun h ↦ hx (D.density_vanish Z x h)) isClosed_Icc

theorem density_compact (Z : D.Data) : HasCompactSupport (D.density Z) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (D.density_support Z)

theorem density_integrable (Z : D.Data) : Integrable (D.density Z) :=
  (D.density_continuous Z).integrable_of_hasCompactSupport (D.density_compact Z)

theorem density_mass (Z : D.Data) :
    (∫ x, ‖D.density Z x‖) ≤ (D.stop - 4) * (20 * ‖Z‖) := by
  have hm : (volume (Icc 4 D.stop)) < ⊤ := measure_Icc_lt_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc 4 D.stop) (f := fun x ↦ ‖D.density Z x‖)
    (fun x hx ↦ by rw [D.density_vanish Z x hx, norm_zero])]
  calc
    _ ≤ ∫ _ in Icc 4 D.stop, 20 * ‖Z‖ := setIntegral_mono_on
      (D.density_integrable Z).norm.integrableOn (integrableOn_const hm.ne)
      measurableSet_Icc (fun x _ ↦ D.density_norm Z x)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (D.hH.trans D.stop_le.le), smul_eq_mul]

end Window
end Froissart.Scalar

/-!
## The single-spectral crossing lift and its bounded real-part operator

The operator is defined by its actual angular projection, including at 4.
Thus no division by a vanishing phase-space factor is used in its definition.
The real and imaginary formulas, growth estimates, and Hölder bounds all use the
same Cauchy transform.
-/

namespace Froissart.Scalar.Window

open BoundedHolder Set MeasureTheory
open scoped Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable (D : Window)

/-- Unsubtracted one-variable dispersion integral normalized for the S wave. -/
def dispersive (Z : D.Data) := Cauchy.transform (D.density Z)

/-- Upper and lower charts of the same one-variable integral. -/
def lips (Z : D.Data) := Cauchy.bank (D.density Z)

/-- Crossing lift of the compact single-spectral density. -/
def amplitude (Z : D.Data) := channelSum (D.dispersive Z)

def trace (Z : D.Data) := channelBanks (D.lips Z)

theorem regular (Z : D.Data) : Cauchy.Regular (D.density Z) D.μ.val (20 * ‖Z‖) :=
  ⟨D.μ.property.1, D.μ.property.2, by positivity, D.density_integrable Z, D.density_holder Z⟩

/-- Uniform operator bound for each individual channel. -/
def channelBound : ℝ := 20 * (Cauchy.factor D.μ.val / 2 + (D.stop - 4))

/-- Uniform Hölder seminorm factor for each individual channel. -/
def channelModulus : ℝ := 20 * Cauchy.factor D.μ.val

theorem channelBound_nonneg : 0 ≤ D.channelBound := by
  have hh : 0 ≤ D.stop - 4 := sub_nonneg.mpr (D.hH.trans D.stop_le.le)
  have hf := Cauchy.factor_nonneg D.μ.val
  unfold channelBound
  positivity

theorem channelModulus_nonneg : 0 ≤ D.channelModulus :=
  mul_nonneg (by norm_num) (Cauchy.factor_nonneg _)

theorem lips_norm (Z : D.Data) (b : Bool) (z : ℂ) :
    ‖D.lips Z b z‖ ≤ D.channelBound * ‖Z‖ := by
  refine ((D.regular Z).bank_bound b z).trans
    ((add_le_add le_rfl (D.density_mass Z)).trans_eq ?_)
  unfold channelBound
  ring

theorem lips_holder (Z : D.Data) (b : Bool) (z : ℂ) (hz : OnSide b z) (w : ℂ) (hw : OnSide b w) :
    dist (D.lips Z b z) (D.lips Z b w) ≤
      D.channelModulus * ‖Z‖ * dist z w ^ D.μ.val := by
  exact ((D.regular Z).bank_holder b z hz w hw).trans_eq (by unfold channelModulus; ring)

theorem agree (Z : D.Data) (b : Bool) (z : ℂ) (hz : ¬OnCut z) :
    D.lips Z b z = D.dispersive Z z :=
  Cauchy.bank_off (D.density_integrable Z) (D.density_compact Z) b
    (Cauchy.not_mem_of_offCut ((D.density_support Z).trans Icc_subset_Ici_self) hz)

theorem hermitian (Z : D.Data) (z : ℂ) : D.dispersive Z (star z) = star (D.dispersive Z z) :=
  Cauchy.transform_star (D.density_real Z) z

theorem dispersive_norm (Z : D.Data) (z : ℂ) (hz : ¬OnCut z) :
    ‖D.dispersive Z z‖ ≤ D.channelBound * ‖Z‖ := by
  rw [← D.agree Z true z hz]
  exact D.lips_norm Z true z

theorem analyticBlock (Z : D.Data) : AnalyticBlock 0 (D.amplitude Z) (D.trace Z) := by
  refine channelSum_of_bounded D.μ.property.1
    (mul_nonneg D.channelModulus_nonneg (norm_nonneg Z))
    (mul_nonneg D.channelBound_nonneg (norm_nonneg Z)) ?_
    (fun z _ ↦ D.hermitian Z z) (D.dispersive_norm Z) (D.agree Z) (D.lips_holder Z)
  intro z hz
  exact (Cauchy.differentiableAt_transform (D.density_integrable Z)
    (Cauchy.not_mem_of_offCut ((D.density_support Z).trans Icc_subset_Ici_self) hz)
    (D.density_compact Z)).differentiableWithinAt

theorem crossing (Z : D.Data) (p : Point) :
    D.amplitude Z p = D.amplitude Z (p.2, p.1) ∧
    D.amplitude Z p = D.amplitude Z (p.1, coordinate .u p) :=
  channelSum_crossing _ _

theorem trace_norm (Z : D.Data) (b : Bank) (p : Point) :
    ‖D.trace Z b p‖ ≤ 3 * D.channelBound * ‖Z‖ := by
  unfold trace channelBanks
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (D.lips_norm _ _ _) (D.lips_norm _ _ _)))
    (D.lips_norm _ _ _)).trans_eq ?_)
  ring

theorem amplitude_norm (Z : D.Data) (p : Point) (hp : p ∈ domain) :
    ‖D.amplitude Z p‖ ≤ 3 * D.channelBound * ‖Z‖ := by
  unfold amplitude channelSum
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (D.dispersive_norm Z _ (hp .s))
      (D.dispersive_norm Z _ (hp .t)))) (D.dispersive_norm Z _ (hp .u))).trans_eq (by ring))

theorem lips_add (Z Y : D.Data) (b : Bool) (z : ℂ) :
    D.lips (Z + Y) b z = D.lips Z b z + D.lips Y b z := by
  unfold lips
  rw [D.density_add]
  exact (D.regular Z).bank_add (D.regular Y) b z

theorem lips_smul (c : ℝ) (Z : D.Data) (b : Bool) (z : ℂ) :
    D.lips (c • Z) b z = c • D.lips Z b z := by
  unfold lips
  rw [D.density_smul]
  exact (D.regular Z).bank_smul c b z

theorem trace_add (Z Y : D.Data) : D.trace (Z + Y) = D.trace Z + D.trace Y := by
  funext b p
  simp only [trace, channelBanks, Pi.add_apply, D.lips_add]
  abel

theorem trace_smul (c : ℝ) (Z : D.Data) : D.trace (c • Z) = c • D.trace Z := by
  funext b p
  simp only [trace, channelBanks, Pi.smul_apply, D.lips_smul, smul_add]

/-- Physical angular row for center-of-mass energy squared s and scattering cosine z. -/
def sample (Z : D.Data) (s z : ℝ) : ℂ := upperTrace (D.trace Z) s ((s - 4) / 2 * (z - 1))

theorem sample_eq (Z : D.Data) (s z : ℝ) :
    D.sample Z s z = D.lips Z true s + D.lips Z true ((s - 4) / 2 * (z - 1) : ℝ) +
      D.lips Z true ((s - 4) / 2 * (-z - 1) : ℝ) := by
  simp only [sample, upperTrace, trace, channelBanks, coordinate]
  congr 2
  push_cast
  ring

theorem sample_integrable (Z : D.Data) {s : ℝ} (hs : 4 ≤ s) :
    IntervalIntegrable (D.sample Z s) volume (-1) 1 :=
  ((continuous_upperTrace (D.analyticBlock Z).boundary hs).comp
    (show Continuous fun z : ℝ ↦ (s - 4) / 2 * (z - 1) by fun_prop)).intervalIntegrable _ _

theorem angle_dist {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (s t : ℝ) :
    dist ((s - 4) / 2 * (z - 1)) ((t - 4) / 2 * (z - 1)) ≤ dist s t := by
  rw [Real.dist_eq, Real.dist_eq, show (s - 4) / 2 * (z - 1) - (t - 4) / 2 * (z - 1)
    = (s - t) * ((z - 1) / 2) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [hz.1,hz.2]))

theorem sample_holder (Z : D.Data) (s t : ℝ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    dist (D.sample Z s z) (D.sample Z t z) ≤
      3 * D.channelModulus * ‖Z‖ * dist s t ^ D.μ.val := by
  have h (a b : ℝ) (hab : dist a b ≤ dist s t) :
      dist (D.lips Z true a) (D.lips Z true b) ≤
      D.channelModulus * ‖Z‖ * dist s t ^ D.μ.val := by
    refine (D.lips_holder Z true a (Cauchy.real_side _ _) b (Cauchy.real_side _ _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg D.channelModulus_nonneg (norm_nonneg _))
    apply Real.rpow_le_rpow dist_nonneg _ D.μ.property.1.le
    rwa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
  have hz' : -z ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [hz.1,hz.2]
  rw [sample_eq, sample_eq]
  exact (dist_add_add_le _ _ _ _).trans
    ((add_le_add ((dist_add_add_le _ _ _ _).trans (add_le_add (h s t le_rfl)
      (h _ _ (angle_dist hz s t)))) (h _ _ (angle_dist hz' s t))).trans_eq (by ring))

/-- The normalized real S projection also has this finite value at threshold. -/
def realProjection (Z : D.Data) (s : Band D.H) : ℝ :=
  (∫ z in (-1 : ℝ)..1, D.sample Z s z).re / 4

theorem realProjection_norm (Z : D.Data) (s : Band D.H) :
    ‖D.realProjection Z s‖ ≤ 3 / 2 * D.channelBound * ‖Z‖ := by
  have hi : ‖∫ z in (-1 : ℝ)..1, D.sample Z s z‖ ≤ 3 * D.channelBound * ‖Z‖ *
      |(1 : ℝ) - -1| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f := D.sample Z s.val) fun z _ ↦
      D.trace_norm Z (fun _ ↦ true) ((s.val : ℂ), (↑((s.val - 4) / 2 * (z - 1)) : ℂ))
  norm_num at hi
  rw [realProjection, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith only [(Complex.abs_re_le_norm _).trans hi]

theorem realProjection_dist (Z : D.Data) (s t : Band D.H) :
    dist (D.realProjection Z s) (D.realProjection Z t) ≤
      3 / 2 * D.channelModulus * ‖Z‖ * dist s t ^ D.μ.val := by
  have hi : ‖∫ z in (-1 : ℝ)..1, D.sample Z s z - D.sample Z t z‖ ≤
      3 * D.channelModulus * ‖Z‖ * dist s t ^ D.μ.val * |(1 : ℝ) - -1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    rw [← dist_eq_norm]
    exact D.sample_holder Z s t ⟨hz.1.le,hz.2⟩
  rw [intervalIntegral.integral_sub (D.sample_integrable Z s.property.1)
      (D.sample_integrable Z t.property.1)] at hi
  norm_num at hi
  rw [Real.dist_eq, realProjection, realProjection, ← sub_div, ← Complex.sub_re,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith only [(Complex.abs_re_le_norm _).trans hi]

def projected (Z : D.Data) : D.Data :=
  ofBounds D.μ (D.realProjection Z)
    (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) D.channelModulus_nonneg) (norm_nonneg _))
    (D.realProjection_norm Z) (D.realProjection_dist Z)

theorem projected_norm (Z : D.Data) :
    ‖D.projected Z‖ ≤ 3 / 2 * (D.channelBound + D.channelModulus) * ‖Z‖ := by
  unfold projected
  exact (norm_ofBounds_le _ _ (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) D.channelBound_nonneg)
    (norm_nonneg _)) _ _ _).trans_eq (by ring)

theorem projected_add (Z Y : D.Data) : D.projected (Z + Y) = D.projected Z + D.projected Y := by
  apply PaperLib.LipschitzSum.ext
  intro x
  let s := x.val
  change D.realProjection (Z + Y) s = D.realProjection Z s + D.realProjection Y s
  have h : D.sample (Z + Y) s = fun z ↦ D.sample Z s z + D.sample Y s z := by
    funext z
    simp only [sample, D.trace_add, upperTrace, Pi.add_apply]
  unfold realProjection
  rw [h, intervalIntegral.integral_add (D.sample_integrable Z s.property.1)
    (D.sample_integrable Y s.property.1), Complex.add_re, add_div]

theorem projected_smul (c : ℝ) (Z : D.Data) : D.projected (c • Z) = c • D.projected Z := by
  apply PaperLib.LipschitzSum.ext
  intro x
  let s := x.val
  change D.realProjection (c • Z) s = c * D.realProjection Z s
  have h : D.sample (c • Z) s = fun z ↦ c • D.sample Z s z := by
    funext z
    simp only [sample, D.trace_smul, upperTrace, Pi.smul_apply]
  unfold realProjection
  rw [h, intervalIntegral.integral_smul, Complex.smul_re,
    smul_eq_mul, mul_div_assoc]

/-- Bounded real-part operator in the exact scalar fixed-point equation. -/
def T : D.Data →L[ℝ] D.Data :=
  LinearMap.mkContinuous
    { toFun := D.projected
      map_add' := D.projected_add
      map_smul' := D.projected_smul }
    (3 / 2 * (D.channelBound + D.channelModulus)) D.projected_norm

theorem T_apply (Z : D.Data) (s : Band D.H) : value (D.T Z) s = D.realProjection Z s := rfl

theorem T_norm : ‖D.T‖ ≤ 3 / 2 * (D.channelBound + D.channelModulus) :=
  D.T.opNorm_le_bound
    (mul_nonneg (by norm_num) (add_nonneg D.channelBound_nonneg D.channelModulus_nonneg))
    D.projected_norm

end Froissart.Scalar.Window
