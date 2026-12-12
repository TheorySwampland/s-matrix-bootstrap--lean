module

public import Froissart.SeedSincClosure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive measures of finite first moment in the angular cone

There is no assumption of a continuous density, finite total mass, or
sigma-finiteness. Only the restriction to the closed positive half-line is
used. The common integrable majorant is 2r. The approximation uses finite
spin sums under a single integral and hence does not require Fubini.

An inequality of measures implies an inequality of every angular coefficient.
The difference of the two angular functions belongs to the same cone, even
when there is no finite measure subtraction available.
-/

@[expose] public section

noncomputable section

open Set Finset Filter MeasureTheory
open scoped Topology ENNReal
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedMixture

def FirstMoment (ν : Measure ℝ) : Prop :=
  IntegrableOn (fun r : ℝ ↦ r) (Ici 0) ν

/-- Twice the first moment, the forward value of the mixture. -/
def mass (ν : Measure ℝ) : ℝ := ∫ r in Ici (0:ℝ), 2*r ∂ν

/-- Angular version of the divided transform Dν at wave number k. -/
def D (ν : Measure ℝ) (k z : ℝ) : ℝ :=
  ∫ r in Ici (0:ℝ), 2*r * Real.sinc (2*(k*r)*Real.sqrt ((1-z)/2)) ∂ν

/-- The nth Legendre weight, including the multiplicity 2n+1. -/
def mode (ν : Measure ℝ) (k : ℝ) (n : ℕ) : ℝ :=
  ∫ r in Ici (0:ℝ), 2*r * SeedSinc.weight (k*r) n ∂ν

def poly (ν : Measure ℝ) (k : ℝ) (N : ℕ) (z : ℝ) :=
  ∑ n ∈ range N, mode ν k n * legendre n z

variable {μ ν : Measure ℝ}

theorem FirstMoment.mono (hν : FirstMoment ν) (h : μ ≤ ν) : FirstMoment μ :=
  IntegrableOn.mono_measure hν h

theorem FirstMoment.smul (hν : FirstMoment ν) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    FirstMoment (c • ν) := by
  unfold FirstMoment IntegrableOn at hν ⊢
  rw [Measure.restrict_smul]
  exact hν.smul_measure hc

theorem FirstMoment.bound (hν : FirstMoment ν) :
    Integrable (fun r : ℝ ↦ 2*r) (ν.restrict (Ici 0)) := by
  change Integrable (fun r : ℝ ↦ r) (ν.restrict (Ici 0)) at hν
  exact hν.const_mul 2

theorem forward (ν : Measure ℝ) (k : ℝ) : D ν k 1 = mass ν := by
  simp [D,mass]

theorem mass_nonneg (ν : Measure ℝ) : 0 ≤ mass ν :=
  setIntegral_nonneg measurableSet_Ici fun _ hr ↦ mul_nonneg (by norm_num) hr

theorem mass_eq (ν : Measure ℝ) : mass ν = 2 * ∫ r in Ici (0:ℝ), r ∂ν :=
  integral_const_mul _ _

private theorem radius_bound {r t : ℝ} (hr : 0 ≤ r) (ht : |t| ≤ 1) :
    ‖2*r*t‖ ≤ 2*r := by
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*r),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) ht

theorem D_integrable (hν : FirstMoment ν) (k z : ℝ) :
    IntegrableOn (fun r : ℝ ↦ 2*r * Real.sinc (2*(k*r)*Real.sqrt ((1-z)/2))) (Ici 0) ν := by
  have hc : Continuous (fun r : ℝ ↦ 2*r * Real.sinc (2*(k*r)*Real.sqrt ((1-z)/2))) := by
    fun_prop
  exact hν.bound.mono' hc.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ici).mono
    fun _ hr ↦ radius_bound hr (Real.abs_sinc_le_one _))

theorem continuous_D (hν : FirstMoment ν) (k : ℝ) : Continuous (D ν k) := by
  unfold D
  exact continuous_of_dominated
    (fun z ↦ (D_integrable hν k z).aestronglyMeasurable)
    (fun _ ↦ (ae_restrict_mem measurableSet_Ici).mono
      fun _ hr ↦ radius_bound hr (Real.abs_sinc_le_one _))
    hν.bound (Eventually.of_forall fun _ ↦ by fun_prop)

theorem D_bound (hν : FirstMoment ν) (k z : ℝ) : |D ν k z| ≤ mass ν := by
  rw [← Real.norm_eq_abs,D,mass]
  exact norm_integral_le_of_norm_le hν.bound ((ae_restrict_mem measurableSet_Ici).mono
    fun _ hr ↦ radius_bound hr (Real.abs_sinc_le_one _))

/-- Each scalar weight is a limit of polynomials, so its measurability
does not need an auxiliary theorem on parameter-dependent integrals. -/
theorem measurable_weight (k : ℝ) (n : ℕ) :
    Measurable (fun r : ℝ ↦ SeedSinc.weight (k*r) n) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N r ↦ ∑ j ∈ range N, SeedSinc.coeff (k*r) j * SeedSinc.monomialWeight j n)
    (fun N ↦ ?_) (tendsto_pi_nhds.mpr fun r ↦ (SeedSinc.hasSum_weight (k*r) n).tendsto_sum_nat)
  apply Continuous.measurable
  exact continuous_finsetSum _ fun j _ ↦ by unfold SeedSinc.coeff; fun_prop

theorem weight_bound (a : ℝ) (n : ℕ) : |SeedSinc.weight a n| ≤ 1 := by
  rw [abs_of_nonneg (SeedSinc.weight_nonneg a n)]
  have h := (SeedSinc.mass_one a).summable.sum_le_tsum {n}
    (fun j _ ↦ SeedSinc.weight_nonneg a j)
  simpa only [Finset.sum_singleton,(SeedSinc.mass_one a).tsum_eq] using h

theorem mode_integrable (hν : FirstMoment ν) (k : ℝ) (n : ℕ) :
    Integrable (fun r : ℝ ↦ 2*r * SeedSinc.weight (k*r) n) (ν.restrict (Ici 0)) :=
  hν.bound.mono' (hν.bound.aestronglyMeasurable.mul (measurable_weight k n).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ici).mono fun _ hr ↦ radius_bound hr (weight_bound _ _))

theorem mode_nonneg (ν : Measure ℝ) (k : ℝ) (n : ℕ) : 0 ≤ mode ν k n := by
  unfold mode
  exact setIntegral_nonneg measurableSet_Ici fun r hr ↦
    mul_nonneg (mul_nonneg (by norm_num) hr) (SeedSinc.weight_nonneg _ _)

theorem mode_mono (h : μ ≤ ν) (hν : FirstMoment ν) (k : ℝ) (n : ℕ) :
    mode μ k n ≤ mode ν k n := by
  unfold mode
  exact integral_mono_measure (Measure.restrict_mono_measure h _)
    ((ae_restrict_mem measurableSet_Ici).mono fun r hr ↦
      mul_nonneg (mul_nonneg (by norm_num) hr) (SeedSinc.weight_nonneg (k*r) n))
    (mode_integrable hν k n)

private theorem spin_integrable (hν : FirstMoment ν) (k : ℝ) (N : ℕ) (z : ℝ) :
    Integrable (fun r : ℝ ↦ 2*r * SeedSinc.spinSum (k*r) N z) (ν.restrict (Ici 0)) := by
  simp only [SeedSinc.spinSum,Finset.mul_sum,← mul_assoc]
  exact integrable_finsetSum _ fun n _ ↦ (mode_integrable hν k n).mul_const (legendre n z)

theorem poly_integral (hν : FirstMoment ν) (k : ℝ) (N : ℕ) (z : ℝ) :
    poly ν k N z = ∫ r in Ici (0:ℝ), 2*r * SeedSinc.spinSum (k*r) N z ∂ν := by
  simp only [SeedSinc.spinSum,Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum (range N)
    (fun n _ ↦ (mode_integrable hν k n).mul_const (legendre n z))]
  simp only [poly,mode,integral_mul_const]

theorem poly_tendsto (hν : FirstMoment ν) (k : ℝ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    Tendsto (fun N ↦ poly ν k N z) atTop (𝓝 (D ν k z)) := by
  simp_rw [poly_integral hν k]
  unfold D
  refine tendsto_integral_of_dominated_convergence (fun r : ℝ ↦ 2*r)
    (fun N ↦ (spin_integrable hν k N z).aestronglyMeasurable) hν.bound ?_ ?_
  · intro N
    exact (ae_restrict_mem measurableSet_Ici).mono fun r hr ↦
      radius_bound hr (SeedSinc.partial_bound (k*r) N hz)
  exact Eventually.of_forall fun r ↦ ((SeedSinc.uniform (k*r)).tendsto_at hz).const_mul (2*r)

theorem sum_mode (hν : FirstMoment ν) (k : ℝ) : HasSum (mode ν k) (mass ν) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (mode_nonneg ν k) _).mpr
  simpa only [poly,Rate.legendre_at_one,mul_one,forward] using
    poly_tendsto hν k (z := 1) (by norm_num)

private theorem positive_bound {b : ℕ → ℝ} {M : ℝ} (hb : ∀ n, 0 ≤ b n) (hs : HasSum b M)
    (N : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    |∑ n ∈ range N, b n * legendre n z| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    ((hs.summable.sum_le_tsum (range N) (fun n _ ↦ hb n)).trans_eq hs.tsum_eq))
  intro n _
  rw [abs_mul,abs_of_nonneg (hb n)]
  exact mul_le_of_le_one_right (hb n) (abs_legendre_le_one _ hz)

theorem poly_positive (ν : Measure ℝ) (k : ℝ) (N : ℕ) : Rate.PosExpansion (poly ν k N) :=
  ⟨range N,mode ν k,fun n _ ↦ mode_nonneg ν k n,fun _ ↦ rfl⟩

theorem posLimit (hν : FirstMoment ν) (k : ℝ) : Rate.PosLimit (mass ν) (D ν k) :=
  ⟨mass_nonneg ν,poly ν k,poly_positive ν k,
    fun N _ hz ↦ positive_bound (mode_nonneg ν k) (sum_mode hν k) N hz,
    fun _ hz ↦ poly_tendsto hν k hz⟩

theorem pair_mode (hν : FirstMoment ν) (k : ℝ) (n : ℕ) :
    Rate.pair (D ν k) (legendre n) = mode ν k n * (1 / (2*(n:ℝ)+1)) := by
  have ht : Tendsto (fun N ↦ Rate.pair (poly ν k N) (legendre n)) atTop
      (𝓝 (Rate.pair (D ν k) (legendre n))) := by
    exact Rate.pair_tendsto
      (fun N ↦ (poly_positive ν k N).continuous.continuousOn) (continuous_legendre n).continuousOn
      (fun N _ hz ↦ positive_bound (mode_nonneg ν k) (sum_mode hν k) N hz)
      (fun _ hz ↦ poly_tendsto hν k hz)
  refine tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [eventually_gt_atTop n] with N hn
  have h := Rate.pair_expansion (S := range N) (w := mode ν k) (f := poly ν k N)
    (fun _ ↦ rfl) (continuous_legendre n).continuousOn
  rw [h,← SeedSinc.pair_diag n]
  exact Finset.sum_eq_single_of_mem n (mem_range.mpr hn)
    (fun j _ hj ↦ by rw [SeedSinc.pair_offdiag hj,mul_zero])

theorem square_integrable (hν : FirstMoment ν) (k : ℝ) (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r * (∑' i, SeedSquare.term n (k*r) i)^2) (Ici 0) ν := by
  have hd : 0 < 2 * (n:ℝ) + 1 := by positivity
  refine ((mode_integrable hν k n).mul_const (1 / (2 * (2*(n:ℝ)+1)))).congr
    (Eventually.of_forall fun r ↦ ?_)
  dsimp only [SeedSinc.weight]
  field_simp

/-- Physical partial-wave coefficients in the half-pairing normalization. -/
theorem pair_eq (hν : FirstMoment ν) (k : ℝ) (n : ℕ) :
    Rate.pair (D ν k) (legendre n) =
      2 * ∫ r in Ici (0:ℝ), r * (∑' i, SeedSquare.term n (k*r) i)^2 ∂ν := by
  rw [pair_mode hν,mode,← integral_mul_const,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun r _ ↦ ?_
  unfold SeedSinc.weight
  have hd : 0 < 2 * (n:ℝ) + 1 := by positivity
  field_simp

theorem pair_nonneg (hν : FirstMoment ν) (k : ℝ) (n : ℕ) :
    0 ≤ Rate.pair (D ν k) (legendre n) := by
  rw [pair_mode hν]
  exact mul_nonneg (mode_nonneg _ _ _) (by positivity)

theorem pair_mono (h : μ ≤ ν) (hν : FirstMoment ν) (k : ℝ) (n : ℕ) :
    Rate.pair (D μ k) (legendre n) ≤ Rate.pair (D ν k) (legendre n) := by
  rw [pair_mode (hν.mono h),pair_mode hν]
  exact mul_le_mul_of_nonneg_right (mode_mono h hν _ _) (by positivity)

/-- The measure order persists under multiplication by another element
of the angular cone, since the difference itself admits positive approximants. -/
theorem posLimit_sub_of_le (h : μ ≤ ν) (hν : FirstMoment ν) (k : ℝ) :
    Rate.PosLimit (mass ν - mass μ) (fun z ↦ D ν k z - D μ k z) := by
  let b := fun n ↦ mode ν k n - mode μ k n
  have hb (n : ℕ) : 0 ≤ b n := sub_nonneg.mpr (mode_mono h hν k n)
  have hs : HasSum b (mass ν - mass μ) := (sum_mode hν k).sub (sum_mode (hν.mono h) k)
  have hp (N : ℕ) (z : ℝ) : poly ν k N z - poly μ k N z =
      ∑ n ∈ range N, b n * legendre n z := by
    simp only [poly,b,sub_mul,Finset.sum_sub_distrib]
  exact ⟨ge_of_tendsto' hs.tendsto_sum_nat (fun _ ↦ sum_nonneg fun n _ ↦ hb n),
    fun N z ↦ poly ν k N z - poly μ k N z,
    fun N ↦ ⟨range N,b,fun n _ ↦ hb n,hp N⟩,
    fun N z hz ↦ by dsimp only; rw [hp]; exact positive_bound hb hs N hz,
    fun _ hz ↦ (poly_tendsto hν k hz).sub (poly_tendsto (hν.mono h) k hz)⟩

/-- A scaled domination such as the convolution estimate in the sector argument. -/
theorem pair_mono_scaled {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : μ ≤ c • ν) (hν : FirstMoment ν) (k : ℝ) (n : ℕ) :
    Rate.pair (D μ k) (legendre n) ≤ c.toReal * Rate.pair (D ν k) (legendre n) := by
  have he : D (c • ν) k = fun z ↦ c.toReal * D ν k z := by
    funext z
    rw [D,D,Measure.restrict_smul,integral_smul_measure,smul_eq_mul]
  have hw := pair_mono h (hν.smul hc) k n
  rwa [he,Rate.pair_smul] at hw

/-- The physical transfer variable of the manuscript. -/
def physical (ν : Measure ℝ) (t : ℝ) :=
  ∫ r in Ici (0:ℝ), 2*r * Real.sinc (r * Real.sqrt (-t)) ∂ν

theorem physical_eq (ν : Measure ℝ) {s : ℝ} (hs : 4 ≤ s) (z : ℝ) :
    physical ν ((s-4)/2*(z-1)) = D ν (Real.sqrt (s-4)/2) z := by
  unfold physical D
  refine setIntegral_congr_fun measurableSet_Ici fun r _ ↦ ?_
  rw [show -((s-4)/2*(z-1)) = (s-4)*((1-z)/2) by ring, Real.sqrt_mul (sub_nonneg.mpr hs)]
  rw [show r * (Real.sqrt (s-4) * Real.sqrt ((1-z)/2)) =
    2*(Real.sqrt (s-4)/2*r) * Real.sqrt ((1-z)/2) by ring]

theorem physical_posLimit (hν : FirstMoment ν) {s : ℝ} (hs : 4 ≤ s) :
    Rate.PosLimit (mass ν) (fun z ↦ physical ν ((s-4)/2*(z-1))) :=
  (posLimit hν (Real.sqrt (s-4)/2)).congr fun z _ ↦ (physical_eq ν hs z).symm

end Froissart.SeedMixture
