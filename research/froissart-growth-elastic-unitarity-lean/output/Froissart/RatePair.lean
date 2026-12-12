module

public import Froissart.RateMarkov
public import Froissart.BoundaryWave
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projection of finite mixtures and their bounded limits -/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped Interval Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- Angular pairing in the normalization of the Neumann integral. -/
def pair (f g : ℝ → ℝ) : ℝ := 1 / 2 * ∫ t in (-1 : ℝ)..1, f t * g t

variable {f g h : ℝ → ℝ}

theorem pair_congr (g : ℝ → ℝ) (hfh : EqOn f h (Icc (-1 : ℝ) 1)) : pair f g = pair h g := by
  unfold pair
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  exact congrArg (· * g t) (hfh ht)

theorem pair_comm (f g : ℝ → ℝ) : pair f g = pair g f := by
  unfold pair
  simp_rw [mul_comm (f _) (g _)]

theorem pair_smul (u : ℝ) (f g : ℝ → ℝ) : pair (fun t => u * f t) g = u * pair f g := by
  unfold pair
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  ring

theorem pair_add (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hh : ContinuousOn h (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    pair (fun t => f t + h t) g = pair f g + pair h g := by
  unfold pair
  simp only [add_mul]
  rw [intervalIntegral.integral_add (f := fun t => f t * g t) (g := fun t => h t * g t)
    ((hf.mul hg).intervalIntegrable_of_Icc (by norm_num))
    ((hh.mul hg).intervalIntegrable_of_Icc (by norm_num)), mul_add]

theorem pair_expansion {S : Finset ℕ} {w : ℕ → ℝ}
    (hf : ∀ z : ℝ, f z = ∑ k ∈ S, w k * legendre k z)
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    pair f g = ∑ k ∈ S, w k * pair (legendre k) g := by
  have hi : ∀ k ∈ S, IntervalIntegrable (fun t => w k * legendre k t * g t) volume (-1) 1 :=
    fun k _ => ((continuousOn_const.mul (continuous_legendre k).continuousOn).mul
      hg).intervalIntegrable_of_Icc (by norm_num)
  unfold pair
  simp only [hf, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact pair_smul (w k) (legendre k) g

theorem PosExpansion.continuous (hf : PosExpansion f) : Continuous f := by
  obtain ⟨S, w, _, he⟩ := hf
  rw [funext he]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_legendre k)

theorem PosExpansion.pair_nonneg (hf : PosExpansion f) (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (h : ∀ k : ℕ, 0 ≤ pair (legendre k) g) : 0 ≤ pair f g := by
  obtain ⟨S, w, hw, he⟩ := hf
  rw [pair_expansion he hg]
  exact Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (h k)

theorem pair_tendsto {F : ℕ → ℝ → ℝ} {C : ℝ}
    (hF : ∀ n, ContinuousOn (F n) (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hb : ∀ n, ∀ t ∈ Icc (-1 : ℝ) 1, |F n t| ≤ C)
    (hl : ∀ t ∈ Icc (-1 : ℝ) 1, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => pair (F n) g) atTop (𝓝 (pair f g)) := by
  have hsub : Ι (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  unfold pair
  apply Tendsto.const_mul
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => C * ‖g t‖)
  · exact Eventually.of_forall fun n =>
      (((hF n).mul hg).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun n => ae_of_all _ fun t ht => ?_
    rw [norm_mul, Real.norm_eq_abs (F n t)]
    exact mul_le_mul_of_nonneg_right (hb n t (hsub ht)) (norm_nonneg _)
  · exact (continuousOn_const.mul hg.norm).intervalIntegrable_of_Icc (by norm_num)
  · exact ae_of_all _ fun t ht => (hl t (hsub ht)).mul_const _

end Froissart.Rate
