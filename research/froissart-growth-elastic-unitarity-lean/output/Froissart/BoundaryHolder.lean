module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder bounds on compact parts of closed banks

The exponent is uniform but the constant may change with the compact set. In
particular, lowering the exponent below uses the actual diameter, not a bound
on the entire cut.
-/

@[expose] public section

namespace Froissart

open Set Filter Metric
open scoped Topology

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {s : Set X} {t : Set Y} {μ ν : ℝ}

/-- The compact-set Hölder estimate with one prescribed exponent. -/
def CompactHolder (μ : ℝ) (s : Set X) (f : X → Y) : Prop :=
  ∀ K : Set X, K ⊆ s → IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * dist x y ^ μ

namespace CompactHolder

theorem of_bound {f : X → Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ μ) :
    CompactHolder μ s f :=
  fun _ hs _ ↦ ⟨C, hC, fun x hx y hy ↦ h x (hs hx) y (hs hy)⟩

theorem const (c : Y) : CompactHolder μ s (fun _ ↦ c) :=
  of_bound (le_refl (0 : ℝ)) (by simp)

/-- A convergent sequence together with its limit is the only compact set needed. -/
theorem continuousOn {f : X → Y} (h : CompactHolder μ s f) (hμ : 0 < μ) :
    ContinuousOn f s := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x hu
  have ht : Tendsto (fun n ↦ (u n : X)) atTop (𝓝 (x : X)) :=
    (continuous_subtypeVal.tendsto x).comp hu
  have hs : insert (x : X) (range fun n ↦ (u n : X)) ⊆ s := by
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact x.property
    · exact (u n).property
  obtain ⟨C, _, hC⟩ := h _ hs ht.isCompact_insert_range
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ hC _ (Or.inr (mem_range_self n)) _ (Or.inl rfl)) ?_
  have hlim := ((tendsto_iff_dist_tendsto_zero.mp ht).rpow_const (Or.inr hμ.le)).const_mul C
  simpa only [Real.zero_rpow hμ.ne', mul_zero] using hlim

theorem mono_exp {f : X → Y} (h : CompactHolder μ s f) (hν : 0 ≤ ν) (hle : ν ≤ μ) :
    CompactHolder ν s f := by
  intro K hs hK
  obtain ⟨C, hC, hf⟩ := h K hs hK
  have hdiff := sub_nonneg.mpr hle
  refine ⟨C * diam K ^ (μ - ν), mul_nonneg hC (Real.rpow_nonneg diam_nonneg _), ?_⟩
  intro x hx y hy
  refine le_trans (hf x hx y hy) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ = dist x y ^ (μ - ν) * dist x y ^ ν := by
      rw [← Real.rpow_add_of_nonneg dist_nonneg hdiff hν, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow dist_nonneg (dist_le_diam_of_mem hK.isBounded hx hy) hdiff)
      (Real.rpow_nonneg dist_nonneg _)

/-- Pull back through a Lipschitz chart. -/
theorem comp {g : Y → Z} {f : X → Y} {L : ℝ} (hg : CompactHolder μ t g)
    (hμ : 0 ≤ μ) (hf : Continuous f) (hm : MapsTo f s t) (hL : 0 ≤ L)
    (h : ∀ x y, dist (f x) (f y) ≤ L * dist x y) :
    CompactHolder μ s (g ∘ f) := by
  intro K hs hK
  obtain ⟨C, hC, hc⟩ := hg (f '' K) (fun _ ⟨_, hx, hfx⟩ ↦ hfx ▸ hm (hs hx)) (hK.image hf)
  refine ⟨C * L ^ μ, mul_nonneg hC (Real.rpow_nonneg hL _), ?_⟩
  intro x hx y hy
  refine le_trans (hc _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)) ?_
  rw [mul_assoc, ← Real.mul_rpow hL dist_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (h x y) hμ) hC

theorem add {f g : X → ℂ} (hf : CompactHolder μ s f) (hg : CompactHolder μ s g) :
    CompactHolder μ s (f + g) := by
  intro K hs hK
  obtain ⟨C, hC, hc⟩ := hf K hs hK
  obtain ⟨D, hD, hd⟩ := hg K hs hK
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro x hx y hy
  rw [add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (hc x hx y hy) (hd x hx y hy))

theorem mul {f g : X → ℂ} (hf : CompactHolder μ s f) (hg : CompactHolder μ s g)
    (hμ : 0 < μ) : CompactHolder μ s (f * g) := by
  intro K hs hK
  obtain ⟨C, hC, hc⟩ := hf K hs hK
  obtain ⟨D, hD, hd⟩ := hg K hs hK
  obtain ⟨R, hR, hr⟩ :=
    (hK.image_of_continuousOn ((hf.continuousOn hμ).mono hs)).isBounded.exists_pos_norm_le
  obtain ⟨S, hS, hs'⟩ :=
    (hK.image_of_continuousOn ((hg.continuousOn hμ).mono hs)).isBounded.exists_pos_norm_le
  refine ⟨R * D + C * S, by positivity, ?_⟩
  intro x hx y hy
  calc
    _ ≤ dist (f x * g x) (f x * g y) + dist (f x * g y) (f y * g y) :=
      dist_triangle _ _ _
    _ = ‖f x‖ * dist (g x) (g y) + dist (f x) (f y) * ‖g y‖ := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, ← mul_sub, ← sub_mul,
        norm_mul, norm_mul]
    _ ≤ R * (D * dist x y ^ μ) + (C * dist x y ^ μ) * S :=
      add_le_add
        (mul_le_mul (hr _ (mem_image_of_mem f hx)) (hd x hx y hy) dist_nonneg hR.le)
        (mul_le_mul (hc x hx y hy) (hs' _ (mem_image_of_mem g hy)) (norm_nonneg _)
          (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)))
    _ = _ := by ring

end CompactHolder

end Froissart
