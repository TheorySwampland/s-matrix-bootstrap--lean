/-
The PaperLib contributors, Apache-2.0. See the accompanying license.
Source: google-deepmind/formal-papers@6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Topology/MetricSpace/LipschitzSeminorm.lean.
Modified for Atlas 61. Retained only the definition, optimal bound, and
additive calculus used by the sum-norm Banach algebra. Removed convexity imports.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

open Set
open scoped NNReal

namespace Metric

section Definitions

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` between pseudometric spaces is *Lipschitz* if it is `LipschitzWith L` for
some nonnegative real constant `L : ℝ≥0`. -/
def IsLipschitz (f : X → Y) : Prop :=
  ∃ L : ℝ≥0, LipschitzWith L f

/-- Explicit equational unfolding of `Metric.IsLipschitz`. -/
lemma isLipschitz_def (f : X → Y) :
    IsLipschitz f = ∃ L : ℝ≥0, LipschitzWith L f :=
  rfl

/-- Characterization of `Metric.IsLipschitz f` by existence of a `LipschitzWith` constant. -/
@[simp, grind =]
lemma isLipschitz_iff {f : X → Y} :
    IsLipschitz f ↔ ∃ L : ℝ≥0, LipschitzWith L f :=
  Iff.rfl

/-- Any map satisfying `LipschitzWith L f` satisfies `Metric.IsLipschitz f`. -/
lemma _root_.LipschitzWith.isLipschitz {f : X → Y} {L : ℝ≥0} (hf : LipschitzWith L f) :
    IsLipschitz f :=
  ⟨L, hf⟩

/-- Real-constant characterization of `Metric.IsLipschitz`: `f` is Lipschitz if and only if there
exists `L : ℝ` with `0 ≤ L` and `dist (f x) (f y) ≤ L * dist x y` for all `x, y : X`. -/
theorem isLipschitz_iff_exists_real {f : X → Y} :
    IsLipschitz f ↔ ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, L.coe_nonneg, hL.dist_le_mul⟩
  · rintro ⟨L, hL₀, hL⟩
    exact ⟨⟨L, hL₀⟩, LipschitzWith.of_dist_le_mul hL⟩

/-- Every Lipschitz map between pseudometric spaces is uniformly continuous. -/
theorem IsLipschitz.uniformContinuous {f : X → Y} (hf : IsLipschitz f) : UniformContinuous f :=
  let ⟨_, hL⟩ := hf; hL.uniformContinuous

/-- Every Lipschitz map between pseudometric spaces is continuous. -/
theorem IsLipschitz.continuous {f : X → Y} (hf : IsLipschitz f) : Continuous f :=
  hf.uniformContinuous.continuous

/-- Every constant map between pseudometric spaces is Lipschitz. -/
theorem isLipschitz_const (y : Y) : IsLipschitz (fun _ : X ↦ y) :=
  (LipschitzWith.const y).isLipschitz

/-- The zero map into a pseudometric space with zero is Lipschitz. -/
theorem isLipschitz_zero [Zero Y] : IsLipschitz (0 : X → Y) :=
  isLipschitz_const 0

/-- The *optimal real Lipschitz seminorm* of a map `f : X → Y` between pseudometric spaces,
defined as the infimum of all nonnegative real Lipschitz constants of `f`. For non-Lipschitz maps
the defining set is empty and `sInf` evaluates to the totalized default `0`. -/
noncomputable def lipschitzSeminorm (f : X → Y) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y}

/-- Explicit equational unfolding of `Metric.lipschitzSeminorm`. -/
lemma lipschitzSeminorm_def (f : X → Y) :
    lipschitzSeminorm f =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y} :=
  rfl

/-- The optimal Lipschitz seminorm is always nonnegative (including for non-Lipschitz maps). -/
theorem lipschitzSeminorm_nonneg (f : X → Y) : 0 ≤ lipschitzSeminorm f :=
  Real.sInf_nonneg fun _ hL ↦ hL.1

end Definitions

section BasicProperties

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Any nonnegative real global Lipschitz bound `L` for `f` bounds `Metric.lipschitzSeminorm f`
from above. -/
theorem lipschitzSeminorm_le_of_forall {f : X → Y} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y : X, dist (f x) (f y) ≤ L * dist x y) : lipschitzSeminorm f ≤ L :=
  csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨hL, h⟩

/-- Attainment of the optimal Lipschitz constant: every Lipschitz map `f` satisfies
`dist (f x) (f y) ≤ lipschitzSeminorm f * dist x y` for all `x, y : X`. -/
theorem dist_le_lipschitzSeminorm_mul_dist {f : X → Y} (hf : IsLipschitz f) (x y : X) :
    dist (f x) (f y) ≤ lipschitzSeminorm f * dist x y := by
  obtain ⟨L₀, hL₀_nonneg, hL₀⟩ := isLipschitz_iff_exists_real.mp hf
  have hne : {L : ℝ | 0 ≤ L ∧ ∀ a b : X, dist (f a) (f b) ≤ L * dist a b}.Nonempty :=
    ⟨L₀, hL₀_nonneg, hL₀⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · have hfx0 : dist (f x) (f y) = 0 :=
      le_antisymm (by simpa [← h0] using hL₀ x y) dist_nonneg
    simp [hfx0, ← h0]
  · have hdiv : dist (f x) (f y) / dist x y ≤ lipschitzSeminorm f :=
      le_csInf hne fun L hL ↦ (div_le_iff₀ hpos).mpr (hL.2 x y)
    exact (div_le_iff₀ hpos).mp hdiv

/-- For a Lipschitz map `f` and `0 ≤ L`, `Metric.lipschitzSeminorm f ≤ L` if and only if `L` is
a global Lipschitz constant for `f`. -/
theorem lipschitzSeminorm_le_iff {f : X → Y} (hf : IsLipschitz f) {L : ℝ} (hL : 0 ≤ L) :
    lipschitzSeminorm f ≤ L ↔ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y :=
  ⟨fun hle x y ↦ (dist_le_lipschitzSeminorm_mul_dist hf x y).trans
    (mul_le_mul_of_nonneg_right hle dist_nonneg), lipschitzSeminorm_le_of_forall hL⟩

/-- Every constant map has Lipschitz seminorm `0`. -/
@[simp]
theorem lipschitzSeminorm_const (y : Y) : lipschitzSeminorm (fun _ : X ↦ y) = 0 :=
  le_antisymm (lipschitzSeminorm_le_of_forall le_rfl fun _ _ ↦ by simp)
    (lipschitzSeminorm_nonneg _)

/-- The zero map has Lipschitz seminorm `0`. -/
@[simp]
theorem lipschitzSeminorm_zero [Zero Y] : lipschitzSeminorm (0 : X → Y) = 0 :=
  lipschitzSeminorm_const 0

end BasicProperties

section SeminormAlgebra

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Negation preserves `Metric.IsLipschitz`. -/
theorem IsLipschitz.neg {f : X → E} (hf : IsLipschitz f) : IsLipschitz (-f) :=
  let ⟨_, hL⟩ := hf; hL.neg.isLipschitz

/-- Pointwise addition of Lipschitz maps into a seminormed additive group is Lipschitz. -/
theorem IsLipschitz.add {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    IsLipschitz (f + g) :=
  let ⟨_, hLf⟩ := hf; let ⟨_, hLg⟩ := hg; (hLf.add hLg).isLipschitz

/-- Pointwise subtraction of Lipschitz maps into a seminormed additive group is Lipschitz. -/
theorem IsLipschitz.sub {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    IsLipschitz (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Negation invariance of `Metric.lipschitzSeminorm` (valid for all functions `f : X → E`,
whether Lipschitz or not). -/
@[simp]
theorem lipschitzSeminorm_neg (f : X → E) : lipschitzSeminorm (-f) = lipschitzSeminorm f := by
  simp only [lipschitzSeminorm_def, Pi.neg_apply, dist_neg_neg]

/-- Subadditivity (triangle inequality) of `Metric.lipschitzSeminorm` for Lipschitz maps. -/
theorem lipschitzSeminorm_add_le {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    lipschitzSeminorm (f + g) ≤ lipschitzSeminorm f + lipschitzSeminorm g := by
  refine lipschitzSeminorm_le_of_forall
    (add_nonneg (lipschitzSeminorm_nonneg f) (lipschitzSeminorm_nonneg g)) fun x y ↦ ?_
  calc dist ((f + g) x) ((f + g) y)
    _ ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le (f x) (g x) (f y) (g y)
    _ ≤ lipschitzSeminorm f * dist x y + lipschitzSeminorm g * dist x y :=
      add_le_add (dist_le_lipschitzSeminorm_mul_dist hf x y)
        (dist_le_lipschitzSeminorm_mul_dist hg x y)
    _ = (lipschitzSeminorm f + lipschitzSeminorm g) * dist x y := (add_mul _ _ _).symm

/-- Triangle inequality for differences of Lipschitz maps. -/
theorem lipschitzSeminorm_sub_le {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    lipschitzSeminorm (f - g) ≤ lipschitzSeminorm f + lipschitzSeminorm g := by
  rw [sub_eq_add_neg]
  simpa only [lipschitzSeminorm_neg] using lipschitzSeminorm_add_le hf hg.neg

end SeminormAlgebra

end Metric
