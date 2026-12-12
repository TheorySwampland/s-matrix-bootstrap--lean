module

public import Froissart.Scalar
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled spectral fixed point with an eliminated S wave

X is the space of admissible auxiliary profiles, F the input to the quadratic
kernel and E the S-wave Banach algebra. The real bilinear map Q may incorporate
complex conjugation in its second argument. Cone invariance and the stated
analytic estimates must be proved separately for the particular seed and
reconstruction. In particular cone invariance is not inferred from smallness.
-/

@[expose] public section

noncomputable section

namespace Froissart.Scalar.Coupled

open Metric Set Function
open scoped NNReal

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedCommRing E] [NormedAlgebra ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radius coefficient uses only the leading seed bound and the kernel.
All second-order constants may be fixed after this choice. -/
def ballCoeff (Q : F →L[ℝ] F →L[ℝ] X) (B : ℝ) := 8 * (1 + ‖Q‖) * B ^ 2

def region (Q : F →L[ℝ] F →L[ℝ] X) (B ε : ℝ) (S : Set X) :=
  S ∩ closedBall (0 : X) (ballCoeff Q B * ε ^ 2)

/-- Quadratic error in the feedback after solving for the S-wave source. -/
def errorCoeff (V : E) (U : E →L[ℝ] F) (L : ℝ) :=
  L + ‖U‖ * (8 * (1 + ‖V‖) * L ^ 2 + L)

def lipCoeff (U : E →L[ℝ] F) (L : ℝ) := (1 + 2 * ‖U‖) * L

def cutoff (T : E →L[ℝ] E) (V : E) (U : E →L[ℝ] F) (Q : F →L[ℝ] F →L[ℝ] X) (B L : ℝ) :=
  min (threshold T V / L)
    (min (B / errorCoeff V U L) (1 / (8 * (1 + ‖Q‖) * B * lipCoeff U L)))

theorem cutoff_pos (T : E →L[ℝ] E) (V : E) (U : E →L[ℝ] F) (Q : F →L[ℝ] F →L[ℝ] X)
    {B L : ℝ} (hB : 0 < B) (hL : 0 < L) : 0 < cutoff T V U Q B L := by
  have ht := threshold_pos T V
  unfold cutoff lipCoeff errorCoeff
  positivity

theorem diagonal_bound (Q : F →L[ℝ] F →L[ℝ] X) {f : F} {B ε : ℝ} (hf : ‖f‖ ≤ 2 * B * ε) :
    ‖Q f f‖ ≤ ballCoeff Q B * ε ^ 2 := by
  have hQ : ‖Q‖ ≤ 1 + ‖Q‖ := le_add_of_nonneg_left zero_le_one
  refine (Q.le_of_opNorm₂_le_of_le hQ hf hf).trans ?_
  unfold ballCoeff
  nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ 1 + ‖Q‖ by positivity) (sq_nonneg B))
    (sq_nonneg ε)]

theorem diagonal_sub_le (Q : F →L[ℝ] F →L[ℝ] X) {f g : F} {B ε : ℝ}
    (hf : ‖f‖ ≤ 2 * B * ε) (hg : ‖g‖ ≤ 2 * B * ε) :
    ‖Q f f - Q g g‖ ≤ 4 * (1 + ‖Q‖) * B * ε * ‖f - g‖ := by
  have hQ : ‖Q‖ ≤ 1 + ‖Q‖ := le_add_of_nonneg_left zero_le_one
  have h : Q f f - Q g g = Q f (f - g) + Q (f - g) g := by
    rw [map_sub, map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [h]
  exact (norm_add_le _ _).trans ((add_le_add
    (Q.le_of_opNorm₂_le_of_le hQ hf le_rfl)
    (Q.le_of_opNorm₂_le_of_le hQ le_rfl hg)).trans_eq (by ring))

/-- Characterization of the corrected small source at given background data. -/
def SmallLift (T : E →L[ℝ] E) (V b d e : E) (δ : ℝ) (Z : E) : Prop :=
  ‖d + Z‖ ≤ radius V δ ∧ d + Z = (b + T Z) ^ 2 + V * (e + (d + Z)) ^ 2

theorem exists_unique_coupled [CompleteSpace E] [CompleteSpace X]
    (T : E →L[ℝ] E) (V : E) (U : E →L[ℝ] F) (Q : F →L[ℝ] F →L[ℝ] X)
    (S : Set X) (hS : IsClosed S) (h0 : (0 : X) ∈ S)
    {B L ε : ℝ} (hB : 0 < B) (hL : 0 < L) (hε : 0 ≤ ε) (hc : ε ≤ cutoff T V U Q B L)
    (e : E) (b d : X → E) (base : X → F)
    (he : ‖e‖ ≤ L * ε)
    (hb : ∀ q ∈ region Q B ε S, ‖b q - T (d q)‖ ≤ L * ε)
    (hd : ∀ q ∈ region Q B ε S, ‖d q‖ ≤ L * ε ^ 2)
    (hf : ∀ q ∈ region Q B ε S, ‖base q‖ ≤ B * ε + L * ε ^ 2)
    (hlip : ∀ q ∈ region Q B ε S, ∀ r ∈ region Q B ε S,
      ‖b q - b r‖ ≤ L * ‖q - r‖ ∧ ‖d q - d r‖ ≤ L * ‖q - r‖ ∧
      ‖base q - base r‖ ≤ L * ‖q - r‖)
    (hcone : ∀ q ∈ region Q B ε S, ∀ Z, SmallLift T V (b q) (d q) e (L * ε) Z →
      Q (base q + U Z) (base q + U Z) ∈ S) :
    ∃! p : X × E, p.1 ∈ region Q B ε S ∧ SmallLift T V (b p.1) (d p.1) e (L * ε) p.2 ∧
      p.1 = Q (base p.1 + U p.2) (base p.1 + U p.2) := by
  let R := region Q B ε S
  have hz : (0 : X) ∈ R :=
    ⟨h0, mem_closedBall_self (by unfold ballCoeff; positivity)⟩
  have hclosed : IsClosed R := hS.inter isClosed_closedBall
  have : CompleteSpace R := hclosed.completeSpace_coe
  obtain ⟨ht, hm, hk⟩ := (show ε ≤ threshold T V / L ∧ ε ≤ B / errorCoeff V U L ∧
      ε ≤ 1 / (8 * (1 + ‖Q‖) * B * lipCoeff U L) by
    simpa only [cutoff, le_min_iff] using hc)
  have hδ : L * ε ≤ threshold T V := by rw [mul_comm]; exact (le_div_iff₀ hL).mp ht
  have hsize : errorCoeff V U L * ε ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ (by unfold errorCoeff; positivity)).mp hm
  have hhalf : 4 * (1 + ‖Q‖) * B * ε * lipCoeff U L ≤ 1 / 2 := by
    have hc' := (le_div_iff₀ (by unfold lipCoeff; positivity :
      0 < 8 * (1 + ‖Q‖) * B * lipCoeff U L)).mp hk
    linarith only [hc']
  let Z : R → E := fun q ↦ lift (hb q q.property) he hδ
  have hs (q : R) : SmallLift T V (b q) (d q) e (L * ε) (Z q) := by
    refine ⟨?_, lift_eq (hb q q.property) he hδ⟩
    unfold Z
    rw [lift_add]
    exact (solve_spec (hb q q.property) he hδ).1
  let G : R → F := fun q ↦ base q + U (Z q)
  have hg (q : R) : ‖G q‖ ≤ 2 * B * ε := by
    have hZ : ‖Z q‖ ≤ radius V (L * ε) + L * ε ^ 2 :=
      (lift_norm_le (hb q q.property) he hδ).trans (add_le_add le_rfl (hd q q.property))
    calc
      ‖G q‖ ≤ (B * ε + L * ε ^ 2) + ‖U‖ * (radius V (L * ε) + L * ε ^ 2) :=
        (norm_add_le _ _).trans (add_le_add (hf q q.property)
          ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg U))))
      _ = B * ε + errorCoeff V U L * ε * ε := by unfold radius errorCoeff; ring
      _ ≤ 2 * B * ε := by linarith only [mul_le_mul_of_nonneg_right hsize hε]
  have hdiff (q r : R) : ‖G q - G r‖ ≤ lipCoeff U L * ‖q.val - r.val‖ := by
    obtain ⟨h₁,h₂,h₃⟩ := hlip q q.property r r.property
    have hZ : ‖Z q - Z r‖ ≤ 2 * L * ‖q.val - r.val‖ :=
      lift_sub_le_of_le (hb q q.property) (hb r r.property) he hδ h₁ h₂
    unfold G
    rw [add_sub_add_comm, ← map_sub]
    exact (norm_add_le _ _).trans ((add_le_add h₃
      ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg U)))).trans_eq
      (by unfold lipCoeff; ring))
  let step : R → R := fun q ↦ ⟨Q (G q) (G q),
    hcone q q.property (Z q) (hs q), mem_closedBall_zero_iff.mpr (diagonal_bound Q (hg q))⟩
  have ht' : ContractingWith (⟨1 / 2, by norm_num⟩ : ℝ≥0) step := by
    refine ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro q r
    change dist (Q (G q) (G q)) (Q (G r) (G r)) ≤ (1 / 2 : ℝ) * dist q.val r.val
    rw [dist_eq_norm, dist_eq_norm]
    refine (diagonal_sub_le Q (hg q) (hg r)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hdiff q r) (by positivity :
      0 ≤ 4 * (1 + ‖Q‖) * B * ε)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
  obtain ⟨q, hq, -⟩ := ht'.exists_fixedPoint (⟨0,hz⟩ : R) (edist_ne_top _ _)
  refine ⟨(q.val,Z q), ⟨q.property, hs q, (congrArg Subtype.val hq.eq).symm⟩, ?_⟩
  rintro ⟨r,Y⟩ ⟨hr,hY,heq⟩
  let r' : R := ⟨r,hr⟩
  have hYr : Y = Z r' := (exists_lift (hb r hr) he hδ).unique hY (hs r')
  have hfr : IsFixedPt step r' := by
    apply Subtype.ext
    change Q (base r + U (Z r')) (base r + U (Z r')) = r
    rw [← hYr]
    exact heq.symm
  have heq' := ht'.fixedPoint_unique' hfr hq
  exact Prod.ext (congrArg Subtype.val heq') (hYr.trans (congrArg Z heq'))

end Froissart.Scalar.Coupled
