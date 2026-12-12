module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small S-wave branch with prescribed absorption

In the notation of the manuscript's finite-energy argument, `V = v²` and `B = b - T d`.
The unknown is the corrected normalized absorption `W`, with the prescribed reserve `e`
kept outside it. The actual single-spectral source is `W - d`. The same radius parameter
can be used for all backgrounds in a ball, so the comparison estimate also applies inside
the coupled map.
-/

@[expose] public section

noncomputable section

namespace Froissart.Scalar

open Filter Function Metric Set
open scoped NNReal Topology

variable {E : Type*} [NormedCommRing E] [NormedAlgebra ℝ E]

/-- A dimensionless upper bound on the size of the normalized background data. -/
def threshold (T : E →L[ℝ] E) (V : E) : ℝ :=
  1 / (8 * (1 + ‖V‖) * (1 + ‖T‖))

/-- Radius of the closed ball for the normalized absorption. -/
def radius (V : E) (δ : ℝ) : ℝ := 8 * (1 + ‖V‖) * δ ^ 2

/-- Polynomial S-wave update including the prescribed absorption `e`. -/
def update (T : E →L[ℝ] E) (V B e W : E) : E :=
  (B + T W) ^ 2 + V * (e + W) ^ 2

theorem threshold_pos (T : E →L[ℝ] E) (V : E) : 0 < threshold T V := by
  unfold threshold
  positivity

omit [NormedAlgebra ℝ E] in
theorem radius_nonneg (V : E) (δ : ℝ) : 0 ≤ radius V δ := by
  unfold radius
  positivity

variable {T : E →L[ℝ] E} {V B e W B' e' W' : E} {δ : ℝ}

theorem small_bounds (h0 : 0 ≤ δ) (hδ : δ ≤ threshold T V) :
    radius V δ ≤ δ ∧ ‖T‖ * radius V δ ≤ δ ∧ 4 * δ * (‖T‖ + ‖V‖) ≤ 1 / 2 := by
  have h : δ * (8 * (1 + ‖V‖) * (1 + ‖T‖)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 8 * (1 + ‖V‖) * (1 + ‖T‖))).mp hδ
  have hr : radius V δ + ‖T‖ * radius V δ ≤ δ := by
    unfold radius
    linarith only [mul_le_mul_of_nonneg_right h h0]
  have hV := radius_nonneg V δ
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (norm_nonneg T) hV)).trans hr,
    (le_add_of_nonneg_left hV).trans hr, ?_⟩
  linarith only [h, h0, mul_nonneg (mul_nonneg h0 (norm_nonneg V)) (norm_nonneg T)]

theorem argument_bounds (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V)
    (hW : ‖W‖ ≤ radius V δ) : ‖B + T W‖ ≤ 2 * δ ∧ ‖e + W‖ ≤ 2 * δ := by
  obtain ⟨hR, hTR, -⟩ := small_bounds ((norm_nonneg B).trans hB) hδ
  have hTW := (T.le_opNorm W).trans
    ((mul_le_mul_of_nonneg_left hW (norm_nonneg T)).trans hTR)
  rw [two_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add hB hTW),
    (norm_add_le _ _).trans (add_le_add he (hW.trans hR))⟩

theorem update_norm_le (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V)
    (hW : ‖W‖ ≤ radius V δ) : ‖update T V B e W‖ ≤ radius V δ / 2 := by
  obtain ⟨hX, hY⟩ := argument_bounds hB he hδ hW
  have sq_le {x : E} (hx : ‖x‖ ≤ 2 * δ) : ‖x ^ 2‖ ≤ (2 * δ) ^ 2 :=
    (norm_pow_le' x (show 0 < 2 by decide)).trans (pow_le_pow_left₀ (norm_nonneg x) hx 2)
  unfold update
  exact (norm_add_le _ _).trans ((add_le_add (sq_le hX)
    ((norm_mul_le V _).trans (mul_le_mul_of_nonneg_left (sq_le hY) (norm_nonneg V)))).trans_eq
      (by unfold radius; ring))

omit [NormedAlgebra ℝ E] in
private theorem norm_sq_sub_sq_le {x y : E} (hx : ‖x‖ ≤ 2 * δ) (hy : ‖y‖ ≤ 2 * δ) :
    ‖x ^ 2 - y ^ 2‖ ≤ 4 * δ * ‖x - y‖ := by
  rw [sq_sub_sq]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))) (norm_nonneg _))

/-- Joint estimate for a change of both background data and iterate. -/
theorem update_sub_le (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hB' : ‖B'‖ ≤ δ) (he' : ‖e'‖ ≤ δ)
    (hδ : δ ≤ threshold T V) (hW : ‖W‖ ≤ radius V δ) (hW' : ‖W'‖ ≤ radius V δ) :
    ‖update T V B e W - update T V B' e' W'‖ ≤
      4 * δ * (‖B - B'‖ + ‖V‖ * ‖e - e'‖) +
      4 * δ * (‖T‖ + ‖V‖) * ‖W - W'‖ := by
  have h0 := (norm_nonneg B).trans hB
  have h4 : 0 ≤ 4 * δ := by positivity
  obtain ⟨hX, hY⟩ := argument_bounds hB he hδ hW
  obtain ⟨hX', hY'⟩ := argument_bounds hB' he' hδ hW'
  have hDX : ‖B + T W - (B' + T W')‖ ≤ ‖B - B'‖ + ‖T‖ * ‖W - W'‖ := by
    rw [show B + T W - (B' + T W') = (B - B') + T (W - W') by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (T.le_opNorm _))
  have hDY : ‖e + W - (e' + W')‖ ≤ ‖e - e'‖ + ‖W - W'‖ := by
    rw [show e + W - (e' + W') = (e - e') + (W - W') by abel]
    exact norm_add_le _ _
  have hDX₂ := (norm_sq_sub_sq_le hX hX').trans (mul_le_mul_of_nonneg_left hDX h4)
  have hDY₂ := (norm_sq_sub_sq_le hY hY').trans (mul_le_mul_of_nonneg_left hDY h4)
  unfold update
  rw [add_sub_add_comm, ← mul_sub]
  exact (norm_add_le _ _).trans ((add_le_add hDX₂
    ((norm_mul_le V _).trans (mul_le_mul_of_nonneg_left hDY₂ (norm_nonneg V)))).trans_eq
      (by ring))

theorem update_contracts (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V)
    (hW : ‖W‖ ≤ radius V δ) (hW' : ‖W'‖ ≤ radius V δ) :
    ‖update T V B e W - update T V B e W'‖ ≤ (1 / 2 : ℝ) * ‖W - W'‖ := by
  have h := update_sub_le hB he hB he hδ hW hW'
  simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (small_bounds ((norm_nonneg B).trans hB) hδ).2.2 (norm_nonneg _))

theorem mapsTo_ball (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    MapsTo (update T V B e) (closedBall 0 (radius V δ)) (closedBall 0 (radius V δ)) := by
  intro W hW
  apply mem_closedBall_zero_iff.mpr
  exact (update_norm_le hB he hδ (mem_closedBall_zero_iff.mp hW)).trans
    (half_le_self (radius_nonneg _ _))

theorem contracting (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    ContractingWith (⟨1 / 2, by norm_num⟩ : ℝ≥0)
      ((mapsTo_ball hB he hδ).restrict (update T V B e) _ _) := by
  refine ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (update T V B e x.val) (update T V B e y.val) ≤
    (1 / 2 : ℝ) * dist x.val y.val
  rw [dist_eq_norm, dist_eq_norm]
  exact update_contracts hB he hδ (mem_closedBall_zero_iff.mp x.property)
    (mem_closedBall_zero_iff.mp y.property)

/-- A small solution is a fixed point with the advertised bound. -/
def SmallSolution (T : E →L[ℝ] E) (V B e : E) (δ : ℝ) (W : E) : Prop :=
  ‖W‖ ≤ radius V δ ∧ W = update T V B e W

theorem solution_sub_le (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hB' : ‖B'‖ ≤ δ) (he' : ‖e'‖ ≤ δ)
    (hδ : δ ≤ threshold T V) (hW : SmallSolution T V B e δ W)
    (hW' : SmallSolution T V B' e' δ W') :
    ‖W - W'‖ ≤ 8 * δ * (‖B - B'‖ + ‖V‖ * ‖e - e'‖) := by
  have h := update_sub_le hB he hB' he' hδ hW.1 hW'.1
  rw [← hW.2, ← hW'.2] at h
  have hc := mul_le_mul_of_nonneg_right
    (small_bounds ((norm_nonneg B).trans hB) hδ).2.2 (norm_nonneg (W - W'))
  linarith only [h, hc]

variable [CompleteSpace E]

/-- Existence and uniqueness on the small ball, with iteration from the zero function. -/
theorem exists_unique (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    ∃! W, SmallSolution T V B e δ W := by
  obtain ⟨W, hW, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete (mapsTo_ball hB he hδ) (contracting hB he hδ)
    (mem_closedBall_self (radius_nonneg V δ)) (edist_ne_top _ _)
  have hs : SmallSolution T V B e δ W := ⟨mem_closedBall_zero_iff.mp hW, hfix.eq.symm⟩
  refine ⟨W, hs, fun W' hW' ↦ ?_⟩
  have h := solution_sub_le hB he hB he hδ hW' hs
  simp only [sub_self, norm_zero, mul_zero, add_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- The branch selected in the same ball for a family of small inputs. -/
def solve (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) : E :=
  (exists_unique hB he hδ).exists.choose

theorem solve_spec (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    SmallSolution T V B e δ (solve hB he hδ) :=
  (exists_unique hB he hδ).exists.choose_spec

theorem solve_sub_le (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hB' : ‖B'‖ ≤ δ) (he' : ‖e'‖ ≤ δ)
    (hδ : δ ≤ threshold T V) :
    ‖solve hB he hδ - solve hB' he' hδ‖ ≤ 8 * δ * (‖B - B'‖ + ‖V‖ * ‖e - e'‖) :=
  solution_sub_le hB he hB' he' hδ (solve_spec hB he hδ) (solve_spec hB' he' hδ)

/-- Iteration from zero converges to the selected branch, without requiring
the map to be contractive on the entire algebra. -/
theorem tendsto_solve (hB : ‖B‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    Tendsto (fun n : ℕ ↦ (update T V B e)^[n] 0) atTop (𝓝 (solve hB he hδ)) := by
  obtain ⟨W, hW, hfix, hc, -⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete (mapsTo_ball hB he hδ) (contracting hB he hδ)
    (mem_closedBall_self (radius_nonneg V δ)) (edist_ne_top _ _)
  have hs : SmallSolution T V B e δ W := ⟨mem_closedBall_zero_iff.mp hW, hfix.eq.symm⟩
  rwa [(exists_unique hB he hδ).unique (solve_spec hB he hδ) hs]

variable {b d b' d' : E}

/-- Compact lift source, subtracting the absorption already in the background. -/
def lift (hb : ‖b - T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) : E :=
  solve hb he hδ - d

theorem lift_add (hb : ‖b - T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    d + lift hb he hδ = solve hb he hδ := by
  unfold lift
  abel

theorem lift_norm_le (hb : ‖b - T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    ‖lift hb he hδ‖ ≤ radius V δ + ‖d‖ :=
  (norm_sub_le _ _).trans <| add_le_add (solve_spec hb he hδ).1 le_rfl

theorem lift_eq (hb : ‖b - T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    d + lift hb he hδ =
      (b + T (lift hb he hδ)) ^ 2 + V * (e + (d + lift hb he hδ)) ^ 2 := by
  rw [lift_add]
  convert (solve_spec hb he hδ).2 using 1
  unfold update lift
  rw [map_sub, show b + (T (solve hb he hδ) - T d) = b - T d + T (solve hb he hδ) by abel]

/-- The single-spectral source is unique in the translated small ball. -/
theorem exists_lift (hb : ‖b - T d‖ ≤ δ) (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    ∃! Z, ‖d + Z‖ ≤ radius V δ ∧
      d + Z = (b + T Z) ^ 2 + V * (e + (d + Z)) ^ 2 := by
  refine ⟨lift hb he hδ, ⟨?_, lift_eq hb he hδ⟩, ?_⟩
  · rw [lift_add]
    exact (solve_spec hb he hδ).1
  rintro Z ⟨hZ, hEq⟩
  apply add_left_cancel (a := d)
  rw [lift_add]
  refine (exists_unique hb he hδ).unique ⟨hZ, ?_⟩ (solve_spec hb he hδ)
  unfold update
  rw [map_add, show b - T d + (T d + T Z) = b + T Z by abel]
  exact hEq

/-- Dependence of the compact source on the forcing with unchanged seed reserve.
This separates the order-one `d` subtraction from the small derivative of `W`. -/
theorem lift_sub_le (hb : ‖b - T d‖ ≤ δ) (hb' : ‖b' - T d'‖ ≤ δ)
    (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) :
    ‖lift hb he hδ - lift hb' he hδ‖ ≤
      8 * δ * (‖b - b'‖ + ‖T‖ * ‖d - d'‖) + ‖d - d'‖ := by
  have hW := solve_sub_le hb he hb' he hδ
  simp only [sub_self, norm_zero, mul_zero, add_zero] at hW
  have h0 := (norm_nonneg _).trans he
  have hD : ‖b - T d - (b' - T d')‖ ≤ ‖b - b'‖ + ‖T‖ * ‖d - d'‖ := by
    rw [show b - T d - (b' - T d') = b - b' - T (d - d') by rw [map_sub]; abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (T.le_opNorm _))
  unfold lift
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans
    (add_le_add (hW.trans (mul_le_mul_of_nonneg_left hD (by positivity))) le_rfl)

/-- The derivative loss from feedback has a uniform Lipschitz bound on a common ball. -/
theorem lift_sub_le_of_le {L D : ℝ} (hb : ‖b - T d‖ ≤ δ) (hb' : ‖b' - T d'‖ ≤ δ)
    (he : ‖e‖ ≤ δ) (hδ : δ ≤ threshold T V) (hdb : ‖b - b'‖ ≤ L * D)
    (hdd : ‖d - d'‖ ≤ L * D) :
    ‖lift hb he hδ - lift hb' he hδ‖ ≤ 2 * L * D := by
  have h0 := (norm_nonneg _).trans he
  have h1 : 8 * δ * (1 + ‖T‖) ≤ 1 := by
    have h : δ * (8 * (1 + ‖V‖) * (1 + ‖T‖)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 8 * (1 + ‖V‖) * (1 + ‖T‖))).mp hδ
    linarith only [h, mul_nonneg (mul_nonneg h0 (norm_nonneg V))
      (show 0 ≤ 1 + ‖T‖ by positivity)]
  refine (lift_sub_le hb hb' he hδ).trans ?_
  calc
    _ ≤ 8 * δ * (L * D + ‖T‖ * (L * D)) + L * D :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add hdb (mul_le_mul_of_nonneg_left hdd (norm_nonneg _))) (by positivity)) hdd
    _ ≤ 2 * L * D := by
      linarith only [mul_le_mul_of_nonneg_right h1 ((norm_nonneg _).trans hdd)]

end Froissart.Scalar
