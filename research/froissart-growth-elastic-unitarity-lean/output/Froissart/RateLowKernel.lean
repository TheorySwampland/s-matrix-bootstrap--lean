module

public import Froissart.RateDifference
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact transfer feedback, including the two heavy endpoints

The jump is always computed from the difference of the two actual charts.
No formula for the light density is applied on the heavy band. The inverse
integration variable puts the entire smooth factor on one compact box.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy Froissart.Reconstruction

namespace Froissart.Rate

def lowBox : Set (ℝ × ℝ × ℝ) :=
  Icc (0:ℝ) (1/20) ×ˢ Icc (4:ℝ) 18 ×ˢ Icc (4:ℝ) 40

/-- The factor y⁻³ has already been removed. The arguments are inverse energy,
the compact physical channel and the transfer where the jump is taken. -/
def lowKernel (p : ℝ × ℝ × ℝ) : ℝ :=
  (physicalWeight p.2.2 p.2.1)⁻¹ *
    (p.2.1^2 / (1 - p.1 * p.2.1) +
     reflected p.2.2 p.2.1 ^ 2 / (1 - p.1 * reflected p.2.2 p.2.1))

theorem lowKernel_smooth : ContDiffOn ℝ 1 lowKernel lowBox := by
  have ha : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => p.1) lowBox := by fun_prop
  have hx : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.1) lowBox := by fun_prop
  have hy : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.2) lowBox := by fun_prop
  have hu : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => reflected p.2.2 p.2.1) lowBox := by
    unfold reflected
    fun_prop
  have hv (p : ℝ × ℝ × ℝ) (hp : p ∈ lowBox) : 0 < p.2.2 := by linarith [hp.2.2.1]
  have hc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => arcosh ((c-p.2.1)/d)) lowBox := by
    apply Real.contDiffOn_arcosh.comp (s := lowBox)
      (f := fun p : ℝ × ℝ × ℝ => (c-p.2.1)/d) (by fun_prop)
    intro p hp
    exact (one_lt_div (by norm_num [d] : 0 < d)).mpr (by unfold c d; linarith [hp.2.1.2])
  have hf : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => p q.2.1) lowBox := by
    simp_rw [p, φ_eq]
    exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.sub hc))
  have hl : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => log (q.2.2 / 4)) lowBox := by
    apply ContDiffOn.log (by fun_prop : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ × ℝ => q.2.2 / 4) lowBox)
    exact fun q hq => (div_pos (hv q hq) (by norm_num)).ne'
  have hD : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => damping q.2.2) lowBox := by
    refine ((contDiffOn_const.add hl).inv ?_).pow 2
    intro q hq
    have h := log_nonneg ((one_le_div (by norm_num : (0:ℝ) < 4)).mpr hq.2.2.1)
    change 1 + log (q.2.2 / 4) ≠ 0
    positivity
  have hW : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => physicalWeight q.2.2 q.2.1) lowBox :=
    (hy.rpow hf (fun q hq => (hv q hq).ne')).mul hD
  refine (hW.inv (fun q hq => (physicalWeight_pos hq.2.2.1 _).ne')).mul
    (((hx.pow 2).div (contDiffOn_const.sub (ha.mul hx)) ?_).add
      ((hu.pow 2).div (contDiffOn_const.sub (ha.mul hu)) ?_))
  · intro q hq
    change 1 - q.1 * q.2.1 ≠ 0
    have h := mul_le_mul hq.1.2 hq.2.1.2 (by linarith [hq.2.1.1])
      (by norm_num : (0:ℝ) ≤ 1/20)
    linarith
  · intro q hq
    change 1 - q.1 * reflected q.2.2 q.2.1 ≠ 0
    have h := mul_nonpos_of_nonneg_of_nonpos hq.1.1 (reflected_nonpos hq.2.2.1 hq.2.1.1)
    linarith

theorem exists_low_bound : ∃ K : ℝ, 0 ≤ K ∧
    (∀ a ∈ lowBox, |lowKernel a| ≤ K) ∧
    ∀ a ∈ lowBox, ∀ b ∈ lowBox, |lowKernel a - lowKernel b| ≤ K * dist a b ^ eighth := by
  have hc : IsCompact lowBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hv : Convex ℝ lowBox := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn lowKernel_smooth.continuousOn
  obtain ⟨B,hB⟩ := lowKernel_smooth.exists_lipschitzOnWith one_ne_zero hv hc
  have ha (a : ℝ × ℝ × ℝ) (h : a ∈ lowBox) : |lowKernel a| ≤ |A| :=
    (Real.norm_eq_abs _).symm.le.trans ((hA a h).trans (le_abs_self _))
  have hA' := abs_nonneg A
  have hB' := B.coe_nonneg
  refine ⟨B + 2 * |A|, by positivity, ?_, ?_⟩
  · intro a h
    exact (ha a h).trans (by linarith)
  intro a h b hb
  rcases le_total (dist a b) 1 with hd | hd
  · rw [← Real.dist_eq]
    exact (hB.dist_le_mul _ h _ hb).trans (mul_le_mul (by linarith)
      (Real.self_le_rpow_of_le_one dist_nonneg hd (by norm_num [eighth])) dist_nonneg (by positivity))
  · apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hd (by norm_num [eighth])))
    exact (abs_sub _ _).trans ((add_le_add (ha _ h) (ha _ hb)).trans (by linarith))

def lowBound : ℝ := exists_low_bound.choose

theorem lowBound_nonneg : 0 ≤ lowBound := exists_low_bound.choose_spec.1

theorem lowBound_size {a : ℝ × ℝ × ℝ} (ha : a ∈ lowBox) : |lowKernel a| ≤ lowBound :=
  exists_low_bound.choose_spec.2.1 a ha

theorem lowBound_dist {a b : ℝ × ℝ × ℝ} (ha : a ∈ lowBox) (hb : b ∈ lowBox) :
    |lowKernel a - lowKernel b| ≤ lowBound * dist a b ^ eighth :=
  exists_low_bound.choose_spec.2.2 a ha b hb

/-- The unnormalized jump through both the light and heavy intervals. -/
def jumpRow (f : ℝ → ℝ → ℝ) (y : ℝ) : ℝ → ℂ :=
  Reconstruction.transferJump (filteredChart (weighted f)) y

def realChartCost (M : ℝ) : ℝ :=
  1 / π * (factor eighth * (3 * M) + 324 * momentCost M)

theorem realChartCost_mul (M : ℝ) : realChartCost M = realChartCost 1 * M := by
  unfold realChartCost momentCost
  ring

theorem realChartCost_nonneg : 0 ≤ realChartCost 1 := by
  have hf := factor_nonneg eighth
  have hm := momentCost_nonneg zero_le_one
  unfold realChartCost
  positivity

variable {f : ℝ → ℝ → ℝ} {M b y v t : ℝ}

theorem Spatial.real_chart_space (h : Spatial f M) (hb : 1 ≤ b) (e : Bool) (y v : ℝ) :
    dist (filteredChart (weighted f) b e y) (filteredChart (weighted f) b e v) ≤
      realChartCost M * b ^ ((7:ℝ)/4) * |y-v| ^ eighth := by
  have hb' := zero_lt_one.trans_le hb
  have hM := h.nonneg
  have hF := factor_nonneg eighth
  have hC := momentCost_nonneg hM
  have hr : Regular (light (weighted f b)) eighth (3*M*b^((3:ℝ)/2)) :=
    ⟨by norm_num [eighth], by norm_num [eighth], by positivity,
      (h.light_regular hb).integral, h.light_holder hb (by norm_num [chartOrder,eighth])⟩
  have hbank := hr.bank_holder e y (real_side e y) v (real_side e v)
  rw [dist_eq_norm (y:ℂ), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hbank
  have hw : dist (conformal e y) (conformal e v) ≤ 4 * |y-v| ^ eighth := by
    rcases le_total |y-v| 1 with hd | hd
    · have hh := Background.smallRoot_holder (by norm_num [c,d] : 1 ≤ (c+d)-(c-d))
        (real_side e y) (real_side e v)
      rw [dist_eq_norm (y:ℂ), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge'
        (abs_nonneg _) hd (by norm_num [eighth]) (by norm_num [eighth])) (by norm_num))
    · apply (dist_le_norm_add_norm _ _).trans
      apply (add_le_add (conformal_root (real_side e y)).unit
        (conformal_root (real_side e v)).unit).trans
      linarith [Real.one_le_rpow hd (by norm_num [eighth] : 0 ≤ eighth)]
  have hp := Real.rpow_le_rpow_of_exponent_le hb (by norm_num : (3:ℝ)/2 ≤ 7/4)
  have hk := hbank.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 3*M)) hF) (by positivity))
  have hm := (h.modeMix_transfer hb (conformal_root (real_side e y)).unit
    (conformal_root (real_side e v)).unit).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  unfold filteredChart chartRow
  apply (normalized_dist _ _ _ _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hk hm) (by positivity))
  exact le_of_eq (by unfold realChartCost; ring)

theorem Spatial.jump_size (h : Spatial f M) (hb : 1 ≤ b) (y : ℝ) :
    ‖jumpRow f y b‖ ≤ 2 * chartCost 1 * M * b ^ ((7:ℝ)/4) := by
  unfold jumpRow Reconstruction.transferJump
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add (h.global_size (real_side true y) hb)
    (h.global_size (real_side false y) hb))
  rw [show chartCost M = chartCost 1 * M by simpa using chartCost_mul 1 M]
  exact le_of_eq (by ring)

theorem Spatial.jump_space (h : Spatial f M) (hb : 1 ≤ b) (y v : ℝ) :
    dist (jumpRow f y b) (jumpRow f v b) ≤
      2 * realChartCost 1 * M * b ^ ((7:ℝ)/4) * |y-v| ^ eighth := by
  unfold jumpRow Reconstruction.transferJump
  apply (dist_sub_sub_le _ _ _ _).trans
  apply le_trans (add_le_add (h.real_chart_space hb true y v) (h.real_chart_space hb false y v))
  rw [realChartCost_mul]
  exact le_of_eq (by ring)

theorem Spatial.jump_gap (h : Spatial f M) (hb : 0 < b) (hy : 20 < y) : jumpRow f y b = 0 := by
  obtain ⟨_,_,hr⟩ := h.regularRows b hb
  exact sub_eq_zero.mpr (chartRow_gap hr hy _ _)

theorem lowBox_mem (hb : 144/7 < b) (ht : t ∈ Icc (4:ℝ) 18) (hy : y ∈ Icc (4:ℝ) 40) :
    (b⁻¹,t,y) ∈ lowBox := by
  have hp : 0 < b := by linarith
  have he : b⁻¹ ≤ 1/20 := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  exact ⟨⟨(inv_pos.mpr hp).le, he⟩, ht, hy⟩

end Froissart.Rate
