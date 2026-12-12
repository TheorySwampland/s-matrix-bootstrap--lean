module

public import Froissart.RateGlobalModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single analytic block from the spatially regular deweighted density

The hypotheses are entirely on a real compact transfer interval and on
positive energies. The full family, the compressed rows, the two crossings
and the prescribed upper absorption use one formula throughout. This is the
filtered correction before the scalar lift, not a solution of the coupled map.
-/

@[expose] public section

noncomputable section

open Real Set Froissart.Cauchy Froissart.Reconstruction
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- The chart bound is linear in the norm bound of the deweighted density. -/
def chartCost (M : ℝ) : ℝ := 1 / π * (bankCost M + 82 * momentCost M)

def holderCost (M : ℝ) : ℝ :=
  1 / π * (factor chartOrder * (3 * M) + 324 * momentCost M)

variable {f : ℝ → ℝ → ℝ} {M y v s t Y : ℝ} {e : Bool} {z u : ℂ}

theorem chartCost_nonneg (hM : 0 ≤ M) : 0 ≤ chartCost M := by
  have ha := bankCost_nonneg hM
  have hb := momentCost_nonneg hM
  unfold chartCost
  positivity

theorem holderCost_nonneg (hM : 0 ≤ M) : 0 ≤ holderCost M := by
  have ha := factor_nonneg chartOrder
  have hb := momentCost_nonneg hM
  unfold holderCost
  positivity

theorem chartCost_mul (M r : ℝ) : chartCost (M * r) = chartCost M * r := by
  unfold chartCost bankCost momentCost
  ring

theorem conformal_holder (hz : OnSide e z) (hu : OnSide e u) :
    dist (conformal e z) (conformal e u) ≤ 4 * dist z u ^ chartOrder := by
  rcases le_total (dist z u) 1 with h | h
  · have hd : 1 ≤ (c+d)-(c-d) := by norm_num [c,d]
    apply le_trans (Background.smallRoot_holder hd hz hu)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge'
      dist_nonneg h (by norm_num [chartOrder]) (by norm_num [chartOrder])) (by norm_num)
  · have hp := Real.one_le_rpow h (by norm_num [chartOrder] : 0 ≤ chartOrder)
    apply (dist_le_norm_add_norm _ _).trans
    apply (add_le_add (conformal_root hz).unit (conformal_root hu).unit).trans
    linarith

theorem normalized_dist (a b c d : ℂ) :
    dist (((1 / π : ℝ) : ℂ) * (a-b)) (((1 / π : ℝ) : ℂ) * (c-d)) ≤
      1 / π * (dist a c + dist b d) := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/π), ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (dist_sub_sub_le _ _ _ _) (by positivity)

theorem Spatial.global_size (h : Spatial f M) (hz : OnSide e z) (hy : 1 ≤ y) :
    ‖filteredChart (weighted f) y e z‖ ≤ chartCost M * y ^ ((7:ℝ)/4) := by
  have hm := momentCost_nonneg h.nonneg
  have hb := bankCost_nonneg h.nonneg
  have hy' := zero_lt_one.trans_le hy
  have hbank := (h.bank_size hy e z).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (3:ℝ)/2 ≤ 7/4)) hb)
  have hmode := (h.modeMix_size hy (conformal_root hz).unit).trans
    (mul_le_mul_of_nonneg_right (show 9 * momentCost M ≤ 82 * momentCost M by linarith)
      (by positivity))
  rw [filteredChart, chartRow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/π)]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hbank hmode)) (by positivity))
  exact le_of_eq (by unfold chartCost; ring)

theorem Spatial.global_relative (h : Spatial f M) (hz : OnSide e z) (hy : 1 ≤ y)
    (hv : y ≤ v) (hv' : v ≤ 2*y) :
    dist (filteredChart (weighted f) v e z) (filteredChart (weighted f) y e z) ≤
      chartCost M * y ^ ((7:ℝ)/4) * log (v/y) ^ chartOrder := by
  have hb := bankCost_nonneg h.nonneg
  have hl := (log_ratio_mem (zero_lt_one.trans_le hy) hv hv').1
  have hbank := (h.bank_relative hy hv hv' e z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy
      (by norm_num : (3:ℝ)/2 ≤ 7/4)) hb) (by positivity))
  have hm := h.modeMix_relative hy hv hv' (conformal_root hz).unit
  unfold filteredChart chartRow
  apply (normalized_dist _ _ _ _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hbank hm) (by positivity))
  exact le_of_eq (by unfold chartCost; ring)

theorem Spatial.global_holder (h : Spatial f M) (hz : OnSide e z) (hu : OnSide e u)
    (hy : 1 ≤ y) :
    dist (filteredChart (weighted f) y e z) (filteredChart (weighted f) y e u) ≤
      holderCost M * y ^ ((7:ℝ)/4) * dist z u ^ chartOrder := by
  have hy' := zero_lt_one.trans_le hy
  have hM := h.nonneg
  have hF := factor_nonneg chartOrder
  have hC := momentCost_nonneg hM
  have hp := Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (3:ℝ)/2 ≤ 7/4)
  have hbank := ((h.light_regular hy).bank_holder e z hz u hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 3 * M)) hF) (by positivity))
  have hm := (h.modeMix_transfer hy (conformal_root hz).unit (conformal_root hu).unit).trans
    (mul_le_mul_of_nonneg_left (conformal_holder hz hu) (by positivity))
  unfold filteredChart chartRow
  apply (normalized_dist _ _ _ _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hbank hm) (by positivity))
  exact le_of_eq (by unfold holderCost; ring)

theorem Spatial.global_tail (h : Spatial f M) (hz : OnSide e z) :
    TailEstimate (fun y => filteredChart (weighted f) y e z) chartOrder (chartCost M) := by
  refine TailEstimate.of_log_power (P := (7:ℝ)/4) (α := chartOrder)
    (by norm_num [chartOrder]) (by norm_num [chartOrder]) (by norm_num [chartOrder])
    le_rfl (chartCost_nonneg h.nonneg) ?_ (fun _ hy => h.global_size hz hy)
      (fun _ hy _ hv hv' => h.global_relative hz hy hv hv')
  intro y hy hy'
  obtain ⟨_,_,hr⟩ := h.regularRows y hy
  exact filteredChart_zero hr ((h.lightFamily τ_mem).low y hy hy') e z

/-- No analytic or boundary hypothesis is placed on the input. -/
theorem Spatial.family (h : Spatial f M) :
    Family (filtered (weighted f)) (filteredChart (weighted f)) (chartOrder / 2) (chartCost M) := by
  apply h.regularRows.family (fun _ _ hz => h.global_tail hz)
  intro e K hK _
  refine ⟨holderCost M, holderCost_nonneg h.nonneg, ?_⟩
  intro z hz u hu y hy
  have h₀ := holderCost_nonneg h.nonneg
  exact (h.global_holder (hK hz) (hK hu) hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by norm_num [chartOrder] : (7:ℝ)/4 ≤ 2-chartOrder))
      h₀) (by positivity))

/-- In particular the family supplies the original compressed rows with the
same coupling power, before the six crossings are summed. -/
theorem Spatial.rows (h : Spatial f M) :
    Rows (compressedRows (filtered (weighted f))) (compressedCharts (filteredChart (weighted f)))
      (chartOrder / 2) (4 * chartCost M) := h.family.rows

abbrev filteredAmplitude (ρ : ℝ → ℝ → ℝ) : Point → ℂ :=
  reconstructed (compressedRows (filtered ρ))

theorem Spatial.analytic (h : Spatial f M) :
    AnalyticBlock (63/32) (filteredAmplitude (weighted f)) (filteredBanks (weighted f)) := by
  rw [show (63:ℝ)/32 = 2 - chartOrder / 2 by norm_num [chartOrder]]
  exact h.family.reconstruction.2.2.1

theorem Spatial.crossing (h : Spatial f M) :
    ∀ p ∈ domain, filteredAmplitude (weighted f) p = filteredAmplitude (weighted f) (p.2,p.1) ∧
      filteredAmplitude (weighted f) p =
        filteredAmplitude (weighted f) (p.1,coordinate .u p) :=
  h.family.reconstruction.2.2.2

theorem Spatial.high_row (h : Spatial f M) (hs : 20 < s) (ht : t ∈ Icc (4-s) 0) :
    (upperTrace (filteredBanks (weighted f)) s t).im =
      row (weighted f s) (degree s) (fraction s) t +
      row (weighted f s) (degree s) (fraction s) (4-s-t) :=
  h.regularRows.high_row h.family hs ht

/-- An all-even-spin absorption identity on the same banks as Spatial.analytic. -/
theorem Spatial.high_projection (h : Spatial f M) (hs : 20 < s) {l : ℕ} (hl : Even l) :
    (partialWave (filteredBanks (weighted f)) l s).im =
      √((s-4)/s) * rowProjection s (weighted f s) (degree s) l (fraction s) :=
  h.regularRows.high_projection h.family hs hl

/-- The actual double jump recovers the real input throughout the light band
when the disjoint support condition holds. -/
theorem Spatial.light_double_jump (h : Spatial f M) (hd : DelayedRows (weighted f) Y)
    (hs : s ∈ Icc (4 : ℝ) 18) (hY : s ≤ Y) (hy : 0 < y) (e : Bool) :
    stJump (filteredBanks (weighted f)) e (s, y) =
      (2 * Complex.I) ^ 2 * (weighted f y s : ℂ) :=
  h.regularRows.light_double_jump h.family hd hs hY hy e

end Froissart.Rate
