/-
The PaperLib contributors, Apache-2.0. See the accompanying license.
Source: google-deepmind/formal-papers@6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Analysis/FunctionSpace/LipschitzSpace/SumNorm.lean.
Modified for Atlas 61. Retained the Banach algebra through line 612, replaced
imports by the seminorm excerpt and Mathlib and exposed the definitions.
-/
module

public import Froissart.ScalarSeminorm
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Function Set
open scoped NNReal Topology

namespace PaperLib

/-! ### Core Structure, Supremum Norm, and Optimal Lipschitz Constant -/

/-- Bundled bounded globally Lipschitz mappings `X → E` equipped with the norm-sum topology
`‖F‖ = supNorm F + lipConst F`. -/
structure LipschitzSum (X E : Type*) [PseudoMetricSpace X] [SeminormedAddCommGroup E] where
  /-- The underlying function of a bounded Lipschitz mapping. -/
  toFun : X → E
  /-- Proof that `toFun` is globally Lipschitz (`Metric.IsLipschitz`). -/
  isLipschitz' : Metric.IsLipschitz toFun
  /-- Proof that `fun x ↦ ‖toFun x‖` is bounded above. -/
  bddAbove' : BddAbove (Set.range (fun x ↦ ‖toFun x‖))

namespace LipschitzSum

section Core

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Coercion of a `LipschitzSum` mapping to its underlying function. -/
instance instFunLike : FunLike (LipschitzSum X E) X E where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `LipschitzSum` mapping is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzSum X E) X E where
  map_continuous f := f.isLipschitz'.continuous

@[simp] theorem toFun_eq_coe (F : LipschitzSum X E) : F.toFun = F := by rfl
theorem coe_mk (f : X → E) (hf : Metric.IsLipschitz f)
    (hb : BddAbove (Set.range (fun x ↦ ‖f x‖))) : ⇑(mk f hf hb) = f := by rfl
@[simp, grind =] theorem mk_apply (f : X → E) (hf : Metric.IsLipschitz f)
    (hb : BddAbove (Set.range (fun x ↦ ‖f x‖))) (x : X) : mk f hf hb x = f x := by rfl
@[ext] theorem ext {F G : LipschitzSum X E} (h : ∀ x, F x = G x) : F = G := DFunLike.ext F G h
/-- Two `LipschitzSum` mappings on an empty domain are equal. -/
theorem eq_of_empty [IsEmpty X] (F G : LipschitzSum X E) : F = G := ext isEmptyElim
/-- The underlying function of a `LipschitzSum` mapping satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz (F : LipschitzSum X E) : Metric.IsLipschitz (F : X → E) := F.isLipschitz'
/-- The range of pointwise norms of a `LipschitzSum` mapping is bounded above. -/
theorem bddAbove (F : LipschitzSum X E) : BddAbove (Set.range (fun x ↦ ‖F x‖)) := F.bddAbove'
/-- Every `LipschitzSum` mapping is continuous. -/
protected theorem continuous (F : LipschitzSum X E) : Continuous (F : X → E) :=
  F.isLipschitz'.continuous

/-- The uniform supremum seminorm `sSup (Set.range (fun x ↦ ‖F x‖))` on `LipschitzSum X E`.
By convention `sSup ∅ = 0` when `X` is empty. -/
noncomputable def supNorm (F : LipschitzSum X E) : ℝ := sSup (Set.range (fun x ↦ ‖F x‖))
/-- Definitional unfolding of `LipschitzSum.supNorm`. -/
theorem supNorm_def (F : LipschitzSum X E) :
    F.supNorm = sSup (Set.range (fun x ↦ ‖F x‖)) := by rfl

/-- The optimal Lipschitz seminorm `Metric.lipschitzSeminorm F` on `LipschitzSum X E`. -/
noncomputable def lipConst (F : LipschitzSum X E) : ℝ := Metric.lipschitzSeminorm (F : X → E)
/-- Definitional unfolding of `LipschitzSum.lipConst`. -/
theorem lipConst_def (F : LipschitzSum X E) :
    F.lipConst = Metric.lipschitzSeminorm (F : X → E) := by rfl

/-- The supremum norm `supNorm F` is always nonnegative (including on empty domains). -/
theorem supNorm_nonneg (F : LipschitzSum X E) : 0 ≤ F.supNorm :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ norm_nonneg _
/-- The Lipschitz seminorm `lipConst F` is always nonnegative. -/
theorem lipConst_nonneg (F : LipschitzSum X E) : 0 ≤ F.lipConst :=
  Metric.lipschitzSeminorm_nonneg F
/-- Pointwise norm bound `‖F x‖ ≤ F.supNorm`. -/
theorem norm_apply_le_supNorm (F : LipschitzSum X E) (x : X) : ‖F x‖ ≤ F.supNorm :=
  le_csSup F.bddAbove ⟨x, rfl⟩
/-- Characterization of `F.supNorm ≤ C` for `0 ≤ C` by uniform pointwise bounds. -/
theorem supNorm_le_iff (F : LipschitzSum X E) {C : ℝ} (hC : 0 ≤ C) :
    F.supNorm ≤ C ↔ ∀ x : X, ‖F x‖ ≤ C :=
  ⟨fun h x ↦ (F.norm_apply_le_supNorm x).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hC⟩
/-- Characterization of `F.supNorm ≤ C` on nonempty domains without assuming `0 ≤ C`. -/
theorem supNorm_le_of_nonempty [Nonempty X] (F : LipschitzSum X E) {C : ℝ} :
    F.supNorm ≤ C ↔ ∀ x : X, ‖F x‖ ≤ C :=
  ⟨fun h x ↦ (F.norm_apply_le_supNorm x).trans h, fun h ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (F.supNorm_le_iff ((norm_nonneg (F x₀)).trans (h x₀))).mpr h⟩
/-- Attainment of the optimal Lipschitz bound `dist (F x) (F y) ≤ F.lipConst * dist x y`. -/
theorem dist_apply_le_lipConst_mul_dist (F : LipschitzSum X E) (x y : X) :
    dist (F x) (F y) ≤ F.lipConst * dist x y :=
  Metric.dist_le_lipschitzSeminorm_mul_dist F.isLipschitz x y
/-- Norm-difference form `‖F x - F y‖ ≤ F.lipConst * dist x y`. -/
theorem norm_sub_apply_le_lipConst_mul_dist (F : LipschitzSum X E) (x y : X) :
    ‖F x - F y‖ ≤ F.lipConst * dist x y := by
  rw [← dist_eq_norm]; exact F.dist_apply_le_lipConst_mul_dist x y
/-- Characterization of `F.lipConst ≤ C` for `0 ≤ C` by the global Lipschitz inequality. -/
theorem lipConst_le_iff (F : LipschitzSum X E) {C : ℝ} (hC : 0 ≤ C) :
    F.lipConst ≤ C ↔ ∀ x y : X, dist (F x) (F y) ≤ C * dist x y :=
  Metric.lipschitzSeminorm_le_iff F.isLipschitz hC

end Core

/-! ### Additive Group, Normed Space, and Banach Space Structure -/

section AddCommGroup

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Zero bounded Lipschitz mapping `x ↦ 0`. -/
instance instZero : Zero (LipschitzSum X E) where
  zero := ⟨0, Metric.isLipschitz_zero, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩
/-- Default inhabitant of `LipschitzSum X E` given by `0`. -/
instance instInhabited : Inhabited (LipschitzSum X E) where default := 0
/-- Pointwise addition of bounded Lipschitz mappings. -/
instance instAdd : Add (LipschitzSum X E) where
  add F G := ⟨F + G, F.isLipschitz.add G.isLipschitz, ⟨F.supNorm + G.supNorm, by
    rintro _ ⟨x, rfl⟩
    exact (norm_add_le _ _).trans
      (add_le_add (F.norm_apply_le_supNorm x) (G.norm_apply_le_supNorm x))⟩⟩
/-- Pointwise negation of a bounded Lipschitz mapping. -/
instance instNeg : Neg (LipschitzSum X E) where
  neg F := ⟨-F, F.isLipschitz.neg,
    ⟨F.supNorm, by rintro _ ⟨x, rfl⟩; simpa using F.norm_apply_le_supNorm x⟩⟩
/-- Pointwise subtraction of bounded Lipschitz mappings. -/
instance instSub : Sub (LipschitzSum X E) where
  sub F G := ⟨F - G, F.isLipschitz.sub G.isLipschitz, ⟨F.supNorm + G.supNorm, by
    rintro _ ⟨x, rfl⟩
    exact (norm_sub_le _ _).trans
      (add_le_add (F.norm_apply_le_supNorm x) (G.norm_apply_le_supNorm x))⟩⟩
/-- Pointwise natural-number scalar multiplication on `LipschitzSum X E`. -/
instance instSMulNat : SMul ℕ (LipschitzSum X E) where
  smul n F := ⟨fun x ↦ n • F x,
    Metric.isLipschitz_iff_exists_real.mpr ⟨(n : ℝ) * F.lipConst,
      mul_nonneg (Nat.cast_nonneg n) F.lipConst_nonneg, fun x y ↦ by
        rw [dist_eq_norm, ← nsmul_sub, mul_assoc]
        exact (norm_nsmul_le (n := n) (a := F x - F y)).trans (mul_le_mul_of_nonneg_left
          (F.norm_sub_apply_le_lipConst_mul_dist x y) (Nat.cast_nonneg n))⟩,
    ⟨(n : ℝ) * F.supNorm, by
      rintro _ ⟨x, rfl⟩
      exact (norm_nsmul_le (n := n) (a := F x)).trans
        (mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (Nat.cast_nonneg n))⟩⟩
/-- Pointwise integer scalar multiplication on `LipschitzSum X E`. -/
instance instSMulInt : SMul ℤ (LipschitzSum X E) where
  smul n F := ⟨fun x ↦ n • F x,
    Metric.isLipschitz_iff_exists_real.mpr ⟨‖n‖ * F.lipConst,
      mul_nonneg (norm_nonneg n) F.lipConst_nonneg, fun x y ↦ by
        rw [dist_eq_norm, ← zsmul_sub, mul_assoc]
        exact (norm_zsmul_le n _).trans (mul_le_mul_of_nonneg_left
          (F.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg n))⟩,
    ⟨‖n‖ * F.supNorm, by
      rintro _ ⟨x, rfl⟩
      exact (norm_zsmul_le n (F x)).trans
        (mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (norm_nonneg n))⟩⟩

theorem coe_zero : ⇑(0 : LipschitzSum X E) = 0 := by rfl
@[simp, grind =] theorem zero_apply (x : X) : (0 : LipschitzSum X E) x = 0 := by rfl
theorem coe_add (F G : LipschitzSum X E) : ⇑(F + G) = ⇑F + ⇑G := by rfl
@[simp, grind =]
theorem add_apply (F G : LipschitzSum X E) (x : X) : (F + G) x = F x + G x := by rfl
theorem coe_neg (F : LipschitzSum X E) : ⇑(-F) = -⇑F := by rfl
@[simp, grind =] theorem neg_apply (F : LipschitzSum X E) (x : X) : (-F) x = -F x := by rfl
theorem coe_sub (F G : LipschitzSum X E) : ⇑(F - G) = ⇑F - ⇑G := by rfl
@[simp, grind =]
theorem sub_apply (F G : LipschitzSum X E) (x : X) : (F - G) x = F x - G x := by rfl
theorem coe_nsmul (n : ℕ) (F : LipschitzSum X E) : ⇑(n • F) = n • ⇑F := by rfl
@[simp, grind =] theorem nsmul_apply (n : ℕ) (F : LipschitzSum X E) (x : X) :
    (n • F) x = n • F x := by rfl
theorem coe_zsmul (n : ℤ) (F : LipschitzSum X E) : ⇑(n • F) = n • ⇑F := by rfl
@[simp, grind =] theorem zsmul_apply (n : ℤ) (F : LipschitzSum X E) (x : X) :
    (n • F) x = n • F x := by rfl

/-- Additive commutative group structure on `LipschitzSum X E`. -/
instance instAddCommGroup : AddCommGroup (LipschitzSum X E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun F n ↦ coe_nsmul n F) (fun F n ↦ coe_zsmul n F)

@[simp] theorem supNorm_zero : (0 : LipschitzSum X E).supNorm = 0 :=
  le_antisymm ((supNorm_le_iff _ le_rfl).mpr fun _ ↦ by simp) (supNorm_nonneg _)
@[simp] theorem lipConst_zero : (0 : LipschitzSum X E).lipConst = 0 :=
  Metric.lipschitzSeminorm_zero
@[simp] theorem supNorm_neg (F : LipschitzSum X E) : (-F).supNorm = F.supNorm := by
  simp only [supNorm_def, neg_apply, norm_neg]
@[simp] theorem lipConst_neg (F : LipschitzSum X E) : (-F).lipConst = F.lipConst :=
  Metric.lipschitzSeminorm_neg F
theorem supNorm_add_le (F G : LipschitzSum X E) : (F + G).supNorm ≤ F.supNorm + G.supNorm :=
  (supNorm_le_iff _ (add_nonneg F.supNorm_nonneg G.supNorm_nonneg)).mpr fun x ↦
    (norm_add_le _ _).trans (add_le_add (F.norm_apply_le_supNorm x) (G.norm_apply_le_supNorm x))
theorem lipConst_add_le (F G : LipschitzSum X E) : (F + G).lipConst ≤ F.lipConst + G.lipConst :=
  Metric.lipschitzSeminorm_add_le F.isLipschitz G.isLipschitz
theorem supNorm_sub_le (F G : LipschitzSum X E) : (F - G).supNorm ≤ F.supNorm + G.supNorm := by
  rw [sub_eq_add_neg]; exact (supNorm_add_le F (-G)).trans_eq (by rw [supNorm_neg])
theorem lipConst_sub_le (F G : LipschitzSum X E) : (F - G).lipConst ≤ F.lipConst + G.lipConst :=
  Metric.lipschitzSeminorm_sub_le F.isLipschitz G.isLipschitz

/-- Sum norm `‖F‖ = F.supNorm + F.lipConst` on `LipschitzSum X E`. -/
noncomputable instance instNorm : Norm (LipschitzSum X E) where norm F := F.supNorm + F.lipConst
/-- Definitional unfolding of the norm on `LipschitzSum X E`. -/
theorem norm_def (F : LipschitzSum X E) : ‖F‖ = F.supNorm + F.lipConst := by rfl
/-- The sum norm identity `‖F‖ = F.supNorm + F.lipConst`. -/
theorem norm_eq_supNorm_add_lipConst (F : LipschitzSum X E) :
    ‖F‖ = F.supNorm + F.lipConst := by rfl
/-- The supremum norm is bounded above by the sum norm. -/
theorem supNorm_le_norm (F : LipschitzSum X E) : F.supNorm ≤ ‖F‖ :=
  le_add_of_nonneg_right F.lipConst_nonneg
/-- The optimal Lipschitz seminorm is bounded above by the sum norm. -/
theorem lipConst_le_norm (F : LipschitzSum X E) : F.lipConst ≤ ‖F‖ :=
  le_add_of_nonneg_left F.supNorm_nonneg
/-- Pointwise norm bound `‖F x‖ ≤ ‖F‖`. -/
theorem norm_apply_le_norm (F : LipschitzSum X E) (x : X) : ‖F x‖ ≤ ‖F‖ :=
  (F.norm_apply_le_supNorm x).trans F.supNorm_le_norm
/-- Distance bound `dist (F x) (F y) ≤ ‖F‖ * dist x y`. -/
theorem dist_apply_le_norm_mul_dist (F : LipschitzSum X E) (x y : X) :
    dist (F x) (F y) ≤ ‖F‖ * dist x y :=
  (F.dist_apply_le_lipConst_mul_dist x y).trans
    (mul_le_mul_of_nonneg_right F.lipConst_le_norm dist_nonneg)

/-- Seminormed additive commutative group structure on `LipschitzSum X E` with distance
`dist F G = ‖F - G‖ = (F - G).supNorm + (F - G).lipConst`. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (LipschitzSum X E) where
  __ := instAddCommGroup; __ := instNorm; dist F G := ‖F - G‖
  dist_self F := by rw [sub_self, norm_def, supNorm_zero, lipConst_zero, add_zero]
  dist_comm F G := by
    rw [show G - F = -(F - G) by abel, norm_def, norm_def, supNorm_neg, lipConst_neg]
  dist_triangle F G H := by
    rw [show F - H = (F - G) + (G - H) by abel, norm_def, norm_def, norm_def]
    linarith [supNorm_add_le (F - G) (G - H), lipConst_add_le (F - G) (G - H)]
  dist_eq F G := by
    rw [show -F + G = -(F - G) by abel, norm_def, norm_def, supNorm_neg, lipConst_neg]

/-- Distance in `LipschitzSum X E` equals `‖F - G‖`. -/
theorem dist_eq_norm_sub (F G : LipschitzSum X E) : dist F G = ‖F - G‖ := by rfl

end AddCommGroup

section NormedAndBanach

/-- Separated normed additive commutative group structure on `LipschitzSum X E` whenever `E` is
a normed additive group (without requiring `X` to be separated or nonempty). -/
noncomputable instance instNormedAddCommGroup {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] : NormedAddCommGroup (LipschitzSum X E) :=
  { instSeminormedAddCommGroup with
    eq_of_dist_eq_zero := fun {F G} hFG ↦ ext fun x ↦ by
      have hsup : (F - G).supNorm = 0 :=
        le_antisymm ((supNorm_le_norm (F - G)).trans_eq hFG) (supNorm_nonneg _)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
        simpa [sub_apply, hsup] using (F - G).norm_apply_le_supNorm x)) }

/-- Completeness of `LipschitzSum X E` whenever `E` is a complete normed additive group. -/
instance instCompleteSpace {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [CompleteSpace E] : CompleteSpace (LipschitzSum X E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨b, hb₀, hub, hb_lim⟩ := cauchySeq_iff_le_tendsto_0.mp hu
  have hpt : ∀ x : X, CauchySeq (fun n ↦ u n x) := fun x ↦ cauchySeq_iff_le_tendsto_0.mpr
    ⟨b, hb₀, fun n m N hn hm ↦ (by rw [dist_eq_norm, ← sub_apply] :
      dist (u n x) (u m x) = ‖(u n - u m) x‖).le.trans
      (((u n - u m).norm_apply_le_norm x).trans (hub n m N hn hm)), hb_lim⟩
  choose gFun hg_tendsto using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  have htail_sup : ∀ n x, ‖u n x - gFun x‖ ≤ b n := fun n x ↦
    le_of_tendsto ((tendsto_const_nhds.sub (hg_tendsto x)).norm)
      (eventually_atTop.mpr ⟨n, fun m hm ↦
        ((u n - u m).norm_apply_le_norm x).trans (hub n m n le_rfl hm)⟩)
  have htail_lip : ∀ n x y, dist (u n x - gFun x) (u n y - gFun y) ≤ b n * dist x y :=
    fun n x y ↦ le_of_tendsto ((tendsto_const_nhds.sub (hg_tendsto x)).dist
      (tendsto_const_nhds.sub (hg_tendsto y))) (eventually_atTop.mpr ⟨n, fun m hm ↦
        ((u n - u m).dist_apply_le_norm_mul_dist x y).trans
          (mul_le_mul_of_nonneg_right (hub n m n le_rfl hm) dist_nonneg)⟩)
  have hg_bdd : BddAbove (Set.range (fun x ↦ ‖gFun x‖)) := ⟨(u 0).supNorm + b 0, by
    rintro _ ⟨x, rfl⟩
    calc ‖gFun x‖ = ‖u 0 x - (u 0 x - gFun x)‖ := by simp
      _ ≤ ‖u 0 x‖ + ‖u 0 x - gFun x‖ := norm_sub_le _ _
      _ ≤ (u 0).supNorm + b 0 := add_le_add ((u 0).norm_apply_le_supNorm x) (htail_sup 0 x)⟩
  have hg_lip : Metric.IsLipschitz gFun := by
    rw [show gFun = ⇑(u 0) - fun x ↦ u 0 x - gFun x by ext x; simp]
    exact (u 0).isLipschitz.sub (Metric.isLipschitz_iff_exists_real.mpr ⟨b 0, hb₀ 0, htail_lip 0⟩)
  let g : LipschitzSum X E := ⟨gFun, hg_lip, hg_bdd⟩
  refine ⟨g, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (by simpa using hb_lim.const_mul 2))⟩
  have hsup : (u n - g).supNorm ≤ b n :=
    (supNorm_le_iff _ (hb₀ n)).mpr fun x ↦ by simpa [g] using htail_sup n x
  have hlip : (u n - g).lipConst ≤ b n :=
    (lipConst_le_iff _ (hb₀ n)).mpr fun x y ↦ by simpa [g] using htail_lip n x y
  rw [dist_eq_norm_sub, norm_def]; linarith

end NormedAndBanach

section NormedSpace

variable {𝕜 X E : Type*} [NormedField 𝕜] [PseudoMetricSpace X] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Pointwise scalar multiplication by `𝕜` on `LipschitzSum X E`. -/
instance instSMul : SMul 𝕜 (LipschitzSum X E) where
  smul c F := ⟨fun x ↦ c • F x,
    Metric.isLipschitz_iff_exists_real.mpr ⟨‖c‖ * F.lipConst,
      mul_nonneg (norm_nonneg c) F.lipConst_nonneg, fun x y ↦ by
        rw [dist_eq_norm, ← smul_sub, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (F.norm_sub_apply_le_lipConst_mul_dist x y)
          (norm_nonneg c)⟩,
    ⟨‖c‖ * F.supNorm, by rintro _ ⟨x, rfl⟩; simpa [norm_smul] using
      mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (norm_nonneg c)⟩⟩

theorem coe_smul (c : 𝕜) (F : LipschitzSum X E) : ⇑(c • F) = c • ⇑F := by rfl
@[simp, grind =]
theorem smul_apply (c : 𝕜) (F : LipschitzSum X E) (x : X) : (c • F) x = c • F x := by rfl

/-- Module structure over `𝕜` on `LipschitzSum X E`. -/
instance instModule : Module 𝕜 (LipschitzSum X E) :=
  DFunLike.coe_injective.module 𝕜 ⟨⟨toFun, coe_zero⟩, coe_add⟩ coe_smul

/-- Scalar tower compatibility for `LipschitzSum X E`. -/
instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [SMul 𝕜₁ 𝕜₂] [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ E] [IsScalarTower 𝕜₁ 𝕜₂ E] :
    IsScalarTower 𝕜₁ 𝕜₂ (LipschitzSum X E) where
  smul_assoc _ _ _ := ext fun _ ↦ smul_assoc _ _ _

private lemma smul_homog_aux (p : LipschitzSum X E → ℝ) (h0 : p 0 = 0)
    (hle : ∀ (c : 𝕜) (F : LipschitzSum X E), p (c • F) ≤ ‖c‖ * p F)
    (c : 𝕜) (F : LipschitzSum X E) : p (c • F) = ‖c‖ * p F := by
  rcases eq_or_ne c 0 with rfl | hc; · simp [h0]
  refine le_antisymm (hle c F) ?_
  calc ‖c‖ * p F = ‖c‖ * p (c⁻¹ • (c • F)) := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ * (‖c⁻¹‖ * p (c • F)) := mul_le_mul_of_nonneg_left (hle c⁻¹ _) (norm_nonneg c)
    _ = p (c • F) := by rw [norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)]

/-- Absolute homogeneity of `supNorm` under scalar multiplication. -/
@[simp] theorem supNorm_smul (c : 𝕜) (F : LipschitzSum X E) :
    (c • F).supNorm = ‖c‖ * F.supNorm :=
  smul_homog_aux supNorm supNorm_zero (fun a G ↦
    (supNorm_le_iff _ (mul_nonneg (norm_nonneg a) G.supNorm_nonneg)).mpr fun x ↦ by
      simpa [norm_smul] using
        mul_le_mul_of_nonneg_left (G.norm_apply_le_supNorm x) (norm_nonneg a)) c F

/-- Absolute homogeneity of `lipConst` under scalar multiplication. -/
@[simp] theorem lipConst_smul (c : 𝕜) (F : LipschitzSum X E) :
    (c • F).lipConst = ‖c‖ * F.lipConst :=
  smul_homog_aux lipConst lipConst_zero (fun a G ↦
    (lipConst_le_iff _ (mul_nonneg (norm_nonneg a) G.lipConst_nonneg)).mpr fun x y ↦ by
      rw [dist_eq_norm, smul_apply, smul_apply, ← smul_sub, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (G.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg a))
    c F

/-- Normed space structure over `𝕜` on `LipschitzSum X E`. -/
instance instNormedSpace : NormedSpace 𝕜 (LipschitzSum X E) where
  norm_smul_le c F := by rw [norm_def, norm_def, supNorm_smul, lipConst_smul, mul_add]

end NormedSpace

/-! ### Banach Algebra and Star-Algebra Structure -/

section Algebra

private lemma dist_mul_apply_le {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) (x y : X) :
    dist (F x * G x) (F y * G y) ≤
      (F.supNorm * G.lipConst + F.lipConst * G.supNorm) * dist x y := by
  have h1 := mul_le_mul (F.norm_apply_le_supNorm x) (G.norm_sub_apply_le_lipConst_mul_dist x y)
    (norm_nonneg _) F.supNorm_nonneg
  have h2 := mul_le_mul (F.norm_sub_apply_le_lipConst_mul_dist x y) (G.norm_apply_le_supNorm y)
    (norm_nonneg _) (mul_nonneg F.lipConst_nonneg dist_nonneg)
  calc dist (F x * G x) (F y * G y)
    _ = ‖F x * (G x - G y) + (F x - F y) * G y‖ := by rw [dist_eq_norm, mul_sub, sub_mul]; abel_nf
    _ ≤ ‖F x‖ * ‖G x - G y‖ + ‖F x - F y‖ * ‖G y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ (F.supNorm * G.lipConst + F.lipConst * G.supNorm) * dist x y :=
        (add_le_add h1 h2).trans_eq (by ring)

private lemma isLipschitz_mul_aux {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) : Metric.IsLipschitz (fun x ↦ F x * G x) :=
  Metric.isLipschitz_iff_exists_real.mpr ⟨F.supNorm * G.lipConst + F.lipConst * G.supNorm,
    add_nonneg (mul_nonneg F.supNorm_nonneg G.lipConst_nonneg)
      (mul_nonneg F.lipConst_nonneg G.supNorm_nonneg), dist_mul_apply_le F G⟩

private lemma bddAbove_mul_aux {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) : BddAbove (Set.range (fun x ↦ ‖F x * G x‖)) :=
  ⟨F.supNorm * G.supNorm, by
    rintro _ ⟨x, rfl⟩
    exact (norm_mul_le _ _).trans
      (mul_le_mul (F.norm_apply_le_supNorm x) (G.norm_apply_le_supNorm x)
        (norm_nonneg _) F.supNorm_nonneg)⟩

private lemma bddAbove_pow_aux {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F : LipschitzSum X A) (n : ℕ) : BddAbove (Set.range (fun x ↦ ‖F x ^ n‖)) :=
  ⟨max ‖(1 : A)‖ (F.supNorm ^ n), by
    rintro _ ⟨x, rfl⟩; cases n with
    | zero => simp [pow_zero]
    | succ m =>
      exact (norm_pow_le' (F x) m.succ_pos).trans
        ((pow_le_pow_left₀ (norm_nonneg _) (F.norm_apply_le_supNorm x) _).trans
          (le_max_right _ _))⟩

private lemma isLipschitz_pow_aux {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F : LipschitzSum X A) : ∀ n : ℕ, Metric.IsLipschitz (fun x ↦ F x ^ n)
  | 0 => by simpa only [pow_zero] using Metric.isLipschitz_const (X := X) (1 : A)
  | n + 1 => by
    let Fn : LipschitzSum X A := ⟨fun x ↦ F x ^ n, isLipschitz_pow_aux F n, bddAbove_pow_aux F n⟩
    rw [show (fun x ↦ F x ^ (n + 1)) = fun x ↦ Fn x * F x from funext fun x ↦ pow_succ _ _]
    exact isLipschitz_mul_aux Fn F

/-- Constant unit `1 : LipschitzSum X A`. -/
instance instOne {X A : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup A] [One A] :
    One (LipschitzSum X A) where
  one := ⟨fun _ ↦ 1, Metric.isLipschitz_const 1, ⟨‖(1 : A)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

theorem coe_one {X A : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup A] [One A] :
    ⇑(1 : LipschitzSum X A) = 1 := by rfl
@[simp, grind =] theorem one_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup A]
    [One A] (x : X) : (1 : LipschitzSum X A) x = 1 := by rfl

/-- Pointwise multiplication on `LipschitzSum X A`. -/
instance instMul {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] :
    Mul (LipschitzSum X A) where
  mul F G := ⟨fun x ↦ F x * G x, by exact isLipschitz_mul_aux F G, by exact bddAbove_mul_aux F G⟩

theorem coe_mul {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) : ⇑(F * G) = ⇑F * ⇑G := by rfl
@[simp, grind =] theorem mul_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) (x : X) : (F * G) x = F x * G x := by rfl

/-- Unital ring structure on `LipschitzSum X A`. -/
instance instRing {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] :
    Ring (LipschitzSum X A) where
  __ := instAddCommGroup; one := 1; mul := (· * ·)
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  left_distrib _ _ _ := ext fun _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := ext fun _ ↦ right_distrib _ _ _
  zero_mul _ := ext fun _ ↦ zero_mul _
  mul_zero _ := ext fun _ ↦ mul_zero _
  npow n F := ⟨fun x ↦ F x ^ n, by exact isLipschitz_pow_aux F n, by exact bddAbove_pow_aux F n⟩
  npow_zero _ := ext fun _ ↦ pow_zero _
  npow_succ _ _ := ext fun _ ↦ pow_succ _ _
  natCast n := ⟨fun _ ↦ n, Metric.isLipschitz_const (n : A),
    ⟨‖(n : A)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  natCast_zero := ext fun _ ↦ Nat.cast_zero
  natCast_succ _ := ext fun _ ↦ Nat.cast_succ _
  intCast n := ⟨fun _ ↦ n, Metric.isLipschitz_const (n : A),
    ⟨‖(n : A)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  intCast_ofNat _ := ext fun _ ↦ Int.cast_natCast _
  intCast_negSucc _ := ext fun _ ↦ Int.cast_negSucc _

theorem coe_pow {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F : LipschitzSum X A) (n : ℕ) : ⇑(F ^ n) = (⇑F) ^ n := by rfl
@[simp, grind =] theorem pow_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F : LipschitzSum X A) (n : ℕ) (x : X) : (F ^ n) x = F x ^ n := by rfl
theorem coe_natCast {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] (n : ℕ) :
    ⇑(n : LipschitzSum X A) = fun _ ↦ (n : A) := by rfl
@[simp, grind =] theorem natCast_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (n : ℕ) (x : X) : (n : LipschitzSum X A) x = n := by rfl
theorem coe_intCast {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] (n : ℤ) :
    ⇑(n : LipschitzSum X A) = fun _ ↦ (n : A) := by rfl
@[simp, grind =] theorem intCast_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (n : ℤ) (x : X) : (n : LipschitzSum X A) x = n := by rfl

/-- Commutative ring structure on `LipschitzSum X A` when `A` is commutative. -/
instance instCommRing {X A : Type*} [PseudoMetricSpace X] [SeminormedCommRing A] :
    CommRing (LipschitzSum X A) :=
  { instRing with mul_comm := fun _ _ ↦ ext fun _ ↦ mul_comm _ _ }

section NormedAlgebra

variable {X A : Type*} [PseudoMetricSpace X]

/-- Submultiplicativity of the supremum norm: `(F * G).supNorm ≤ F.supNorm * G.supNorm`. -/
theorem supNorm_mul_le [SeminormedRing A] (F G : LipschitzSum X A) :
    (F * G).supNorm ≤ F.supNorm * G.supNorm :=
  (supNorm_le_iff _ (mul_nonneg F.supNorm_nonneg G.supNorm_nonneg)).mpr fun x ↦
    (norm_mul_le _ _).trans (mul_le_mul (F.norm_apply_le_supNorm x)
      (G.norm_apply_le_supNorm x) (norm_nonneg _) F.supNorm_nonneg)

/-- Product-rule estimate for the optimal Lipschitz constant. -/
theorem lipConst_mul_le [SeminormedRing A] (F G : LipschitzSum X A) :
    (F * G).lipConst ≤ F.supNorm * G.lipConst + F.lipConst * G.supNorm :=
  (lipConst_le_iff _ (add_nonneg (mul_nonneg F.supNorm_nonneg G.lipConst_nonneg)
    (mul_nonneg F.lipConst_nonneg G.supNorm_nonneg))).mpr fun x y ↦ by
    simpa [mul_apply] using dist_mul_apply_le F G x y

theorem supNorm_one_le [SeminormedAddCommGroup A] [One A] :
    (1 : LipschitzSum X A).supNorm ≤ ‖(1 : A)‖ :=
  (supNorm_le_iff _ (norm_nonneg _)).mpr fun _ ↦ le_rfl

@[simp] theorem supNorm_one [Nonempty X] [SeminormedAddCommGroup A] [One A] [NormOneClass A] :
    (1 : LipschitzSum X A).supNorm = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_antisymm (by simpa using supNorm_one_le (X := X) (A := A))
    (by simpa using (1 : LipschitzSum X A).norm_apply_le_supNorm x₀)

@[simp] theorem lipConst_one [SeminormedAddCommGroup A] [One A] :
    (1 : LipschitzSum X A).lipConst = 0 := Metric.lipschitzSeminorm_const (1 : A)

theorem norm_one_le [SeminormedAddCommGroup A] [One A] :
    ‖(1 : LipschitzSum X A)‖ ≤ ‖(1 : A)‖ := by
  rw [norm_def, lipConst_one, add_zero]; exact supNorm_one_le

/-- Normed ring structure on `LipschitzSum X A` with `‖F * G‖ ≤ ‖F‖ * ‖G‖`. -/
noncomputable instance instNormedRing [NormedRing A] : NormedRing (LipschitzSum X A) where
  __ := instRing; __ := instNormedAddCommGroup; dist_eq := instSeminormedAddCommGroup.dist_eq
  norm_mul_le F G := by
    rw [norm_def, norm_def, norm_def]
    have hprod : 0 ≤ F.lipConst * G.lipConst := mul_nonneg F.lipConst_nonneg G.lipConst_nonneg
    linarith [supNorm_mul_le F G, lipConst_mul_le F G]

/-- Commutative normed ring structure on `LipschitzSum X A`. -/
noncomputable instance instNormedCommRing [NormedCommRing A] :
    NormedCommRing (LipschitzSum X A) where __ := instCommRing; __ := instNormedRing

/-- Unit norm `‖1‖ = 1` on `LipschitzSum X A` when `X` is nonempty and `NormOneClass A`. -/
instance instNormOneClass [Nonempty X] [SeminormedAddCommGroup A] [One A] [NormOneClass A] :
    NormOneClass (LipschitzSum X A) where
  norm_one := by rw [norm_def, supNorm_one, lipConst_one, add_zero]

/-- `𝕜`-algebra structure on `LipschitzSum X A`. -/
instance instAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] :
    Algebra 𝕜 (LipschitzSum X A) where
  algebraMap :=
    { toFun := fun c ↦
        ⟨fun _ ↦ algebraMap 𝕜 A c, Metric.isLipschitz_const _,
          ⟨‖algebraMap 𝕜 A c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
      map_one' := ext fun _ ↦ (algebraMap 𝕜 A).map_one
      map_mul' _ _ := ext fun _ ↦ (algebraMap 𝕜 A).map_mul _ _
      map_zero' := ext fun _ ↦ (algebraMap 𝕜 A).map_zero
      map_add' _ _ := ext fun _ ↦ (algebraMap 𝕜 A).map_add _ _ }
  commutes' _ _ := ext fun _ ↦ Algebra.commutes' _ _
  smul_def' _ _ := ext fun _ ↦ Algebra.smul_def' _ _

@[simp] theorem algebraMap_apply {𝕜 : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    (c : 𝕜) (x : X) : algebraMap 𝕜 (LipschitzSum X A) c x = algebraMap 𝕜 A c := by rfl

/-- Normed `𝕜`-algebra structure on `LipschitzSum X A`. -/
noncomputable instance instNormedAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] : NormedAlgebra 𝕜 (LipschitzSum X A) where
  __ := instAlgebra; __ := instNormedSpace

end NormedAlgebra

end Algebra


end LipschitzSum
end PaperLib
