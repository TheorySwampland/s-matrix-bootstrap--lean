module

public import Froissart.CauchyHolder
public import Froissart.CauchyExtension
public import ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy limits and estimates on both closed half-planes

On either closed half-plane the chart is the unique Hölder extension from its
interior. Away from the real axis both chart functions are defined by the same
Cauchy integral. On the real axis outside the support the two extensions agree.
-/

@[expose] public section

noncomputable section

namespace Froissart.Cauchy

open Filter Metric Set MeasureTheory
open scoped Topology NNReal
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Open half-plane adjacent to the chosen bank. -/
def openHalf (b : Bool) : Set ℂ := {z | if b then 0 < z.im else z.im < 0}

theorem side_closure (b : Bool) {z : ℂ} (hz : OnSide b z) : z ∈ closure (openHalf b) := by
  rw [Metric.mem_closure_iff]
  intro r hr
  have h := half_pos hr
  cases b
  · refine ⟨z - (↑(r / 2) : ℂ) * Complex.I, ?_, ?_⟩
    · simp only [openHalf, mem_ofPred_eq, Bool.false_eq_true, ite_false, Complex.sub_im,
        Complex.mul_I_im, Complex.ofReal_re]
      exact sub_neg.mpr ((show z.im ≤ 0 from hz).trans_lt h)
    · simpa [dist_eq_norm, abs_of_pos hr] using half_lt_self hr
  · refine ⟨z + (↑(r / 2) : ℂ) * Complex.I, ?_, ?_⟩
    · simp only [openHalf, mem_ofPred_eq, ite_true, Complex.add_im, Complex.mul_I_im,
        Complex.ofReal_re]
      exact add_pos_of_nonneg_of_pos hz h
    · simpa [dist_eq_norm, abs_of_pos hr] using half_lt_self hr

theorem openHalf_nonreal {b : Bool} {z : ℂ} (hz : z ∈ openHalf b) : z.im ≠ 0 := by
  cases b
  · exact (show z.im < 0 from hz).ne
  · exact (show 0 < z.im from hz).ne'

theorem real_side (b : Bool) (x : ℝ) : OnSide b x := by
  cases b <;> simp [OnSide]

theorem side_of_real (b : Bool) {z : ℂ} (hz : z.im = 0) : OnSide b z := by
  cases b <;> simp [OnSide, hz]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Boundary chart, with the interior amplitude used on every non-real argument. -/
def bank (f : ℝ → E) (b : Bool) (z : ℂ) : E :=
  if z.im = 0 then extendFrom (openHalf b) (transform f) z else transform f z

/-- Integrable density with a specified global Hölder bound.
The scalar compact lift will be an instance, as can decaying noncompact data. -/
structure Regular (f : ℝ → E) (μ C : ℝ) : Prop where
  pos : 0 < μ
  lt_one : μ < 1
  nonneg : 0 ≤ C
  integral : Integrable f
  holder : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ μ

variable {f g : ℝ → E} {μ C D : ℝ} {z w : ℂ}

theorem bank_nonreal (f : ℝ → E) (b : Bool) (hz : z.im ≠ 0) :
    bank f b z = transform f z := ite_eq_right hz

theorem bank_off (hf : Integrable f) (hc : HasCompactSupport f) (b : Bool)
    (hz : z ∉ ((↑) : ℝ → ℂ) '' tsupport f) : bank f b z = transform f z := by
  by_cases h : z.im = 0
  · rw [bank, ite_eq_left h]
    exact extendFrom_eq (side_closure b (side_of_real b h))
      (differentiableAt_transform hf hz hc).continuousAt.continuousWithinAt
  · exact bank_nonreal f b h

omit [NormedSpace ℂ E] in
theorem not_mem_of_offCut (h : tsupport f ⊆ Ici 4) (hz : ¬OnCut z) :
    z ∉ ((↑) : ℝ → ℂ) '' tsupport f := by
  rintro ⟨x, hx, rfl⟩
  exact hz ⟨rfl, h hx⟩

theorem transform_add (hf : Integrable f) (hg : Integrable g) (hz : z.im ≠ 0) :
    transform (f + g) z = transform f z + transform g z := by
  simp only [transform, Pi.add_apply, smul_add]
  exact integral_add (integrable_kernel_smul hf hz) (integrable_kernel_smul hg hz)

theorem transform_smul (f : ℝ → E) (c : ℝ) (z : ℂ) :
    transform (c • f) z = c • transform f z := by
  simp only [transform, Pi.smul_apply, smul_comm (kernel z _) c]
  exact integral_smul _ _

namespace Regular

omit [NormedSpace ℂ E] in
theorem continuous (h : Regular f μ C) : Continuous f := by
  have H : HolderOnWith ⟨C, h.nonneg⟩ ⟨μ, h.pos.le⟩ f univ :=
    holder_of_dist_le fun x _ y _ ↦ h.holder x y
  exact continuousOn_univ.mp (H.continuousOn h.pos)

omit [NormedSpace ℂ E] in
theorem add (h : Regular f μ C) (k : Regular g μ D) : Regular (f + g) μ (C + D) := by
  refine ⟨h.pos, h.lt_one, add_nonneg h.nonneg k.nonneg, h.integral.add k.integral, ?_⟩
  intro x y
  rw [Pi.add_apply, Pi.add_apply, add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (h.holder x y) (k.holder x y))

theorem smul (h : Regular f μ C) (c : ℝ) : Regular (c • f) μ (‖c‖ * C) := by
  refine ⟨h.pos, h.lt_one, mul_nonneg (norm_nonneg _) h.nonneg, h.integral.smul c, ?_⟩
  intro x y
  rw [Pi.smul_apply, Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.holder x y) (norm_nonneg _)

variable [CompleteSpace E]

theorem holderOn_transform (h : Regular f μ C) (b : Bool) :
    HolderOnWith ⟨factor μ * C, mul_nonneg (factor_nonneg μ) h.nonneg⟩ ⟨μ, h.pos.le⟩
      (transform f) (openHalf b) := by
  refine holder_of_dist_le fun z hz w hw ↦
    transform_holder h.pos h.lt_one h.nonneg h.integral h.holder ?_
  cases b
  · exact mul_pos_of_neg_of_neg hz hw
  · exact mul_pos hz hw

theorem bank_eq_extendFrom (h : Regular f μ C) (b : Bool) (hz : OnSide b z) :
    bank f b z = extendFrom (openHalf b) (transform f) z := by
  by_cases hz' : z.im = 0
  · exact ite_eq_left hz'
  rw [bank_nonreal f b hz']
  apply ((holder_extendFrom_closure (h.holderOn_transform b) h.pos).1 _).symm
  cases b
  · exact lt_of_le_of_ne hz hz'
  · exact lt_of_le_of_ne hz (Ne.symm hz')

/-- Unrestricted approach within the selected half-plane, including tangential limits. -/
theorem limit (h : Regular f μ C) (b : Bool) (hz : OnSide b z) :
    Tendsto (transform f) (𝓝[openHalf b] z) (𝓝 (bank f b z)) := by
  rw [h.bank_eq_extendFrom b hz]
  exact holder_tendsto_extendFrom (h.holderOn_transform b) h.pos (side_closure b hz)

theorem bank_holder (h : Regular f μ C) (b : Bool) (z : ℂ) (hz : OnSide b z)
    (w : ℂ) (hw : OnSide b w) :
    dist (bank f b z) (bank f b w) ≤ factor μ * C * dist z w ^ μ := by
  rw [h.bank_eq_extendFrom b hz, h.bank_eq_extendFrom b hw]
  exact (holder_extendFrom_closure (h.holderOn_transform b) h.pos).2.dist_le
    (side_closure b hz) (side_closure b hw)

theorem bank_bound (h : Regular f μ C) (b : Bool) (z : ℂ) :
    ‖bank f b z‖ ≤ factor μ / 2 * C + ∫ x, ‖f x‖ := by
  by_cases hz : z.im = 0
  · have hs := side_of_real b hz
    have := mem_closure_iff_nhdsWithin_neBot.mp (side_closure b hs)
    refine le_of_tendsto (h.limit b hs).norm (eventually_nhdsWithin_of_forall fun w hw ↦ ?_)
    exact transform_bound h.pos h.lt_one h.nonneg h.integral h.holder (openHalf_nonreal hw)
  rw [bank_nonreal f b hz]
  exact transform_bound h.pos h.lt_one h.nonneg h.integral h.holder hz

theorem bank_add (h : Regular f μ C) (k : Regular g μ D) (b : Bool) (z : ℂ) :
    bank (f + g) b z = bank f b z + bank g b z := by
  by_cases hz : z.im = 0
  · have hs := side_of_real b hz
    have := mem_closure_iff_nhdsWithin_neBot.mp (side_closure b hs)
    refine tendsto_nhds_unique ((h.add k).limit b hs)
      (((h.limit b hs).add (k.limit b hs)).congr' ?_)
    exact eventually_nhdsWithin_of_forall fun w hw ↦
      (transform_add h.integral k.integral (openHalf_nonreal hw)).symm
  simp only [bank_nonreal _ b hz, transform_add h.integral k.integral hz]

theorem bank_smul (h : Regular f μ C) (c : ℝ) (b : Bool) (z : ℂ) :
    bank (c • f) b z = c • bank f b z := by
  by_cases hz : z.im = 0
  · have hs := side_of_real b hz
    have := mem_closure_iff_nhdsWithin_neBot.mp (side_closure b hs)
    refine tendsto_nhds_unique ((h.smul c).limit b hs)
      (((h.limit b hs).const_smul c).congr' ?_)
    exact Eventually.of_forall fun w ↦ (transform_smul f c w).symm
  simp only [bank_nonreal _ b hz, transform_smul]

/-- Bounded complex-linear probes, including evaluation of another Hölder
variable, commute with the closed-bank extension on the real axis. -/
theorem map_bank {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : E →L[ℂ] G) (h : Regular f μ C) (b : Bool) (x : ℝ) :
    L (bank f b x) = bank (L ∘ f) b x := by
  have hs := real_side b x
  rw [show bank (L ∘ f) b x = extendFrom (openHalf b) (transform (L ∘ f)) x by simp [bank]]
  refine (extendFrom_eq (side_closure b hs)
    (((L.continuous.tendsto _).comp (h.limit b hs)).congr' ?_)).symm
  refine eventually_nhdsWithin_of_forall fun w hw ↦ ?_
  change L (transform f w) = transform (L ∘ f) w
  unfold transform
  rw [← L.integral_comp_comm (integrable_kernel_smul h.integral (openHalf_nonreal hw))]
  simp only [map_smul, Function.comp_apply]

end Regular

end Froissart.Cauchy
