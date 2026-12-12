module

public import Froissart.RateWeight
public import Froissart.RateReconstruction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform regularity of the light Cauchy term

The spatial and energy seminorms of the deweighted density are separate.
The only mixed estimate used for the resulting light charts follows by
interpolating after the density has been fixed. The exponent of the space
for any nonlinear iteration is not changed here.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory Froissart.Cauchy
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- The extra hypotheses on the deweighted input required for the entire cut.
The two zeros are the boundary values of its extension by zero. -/
structure Spatial (f : ℝ → ℝ → ℝ) (M : ℝ) : Prop extends Deweighted f M where
  left : ∀ y : ℝ, 4 ≤ y → f y 4 = 0
  right : ∀ y : ℝ, 4 ≤ y → f y 18 = 0
  holder : ∀ y : ℝ, 4 ≤ y → ∀ x ∈ Icc (4 : ℝ) 18, ∀ x' ∈ Icc (4 : ℝ) 18,
    |f y x - f y x'| ≤ M * |x - x'| ^ ((1:ℝ) / 8)

/-- The exponent for the transfer Cauchy transform before reconstructing in energy. -/
abbrev chartOrder : ℝ := 1 / 16

variable {x x' y v M ν : ℝ} {f : ℝ → ℝ → ℝ}

theorem one_le_D_light (hx : x ∈ Icc (4 : ℝ) 18) : 1 ≤ D x := by
  unfold D c d
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (18 - x), hx.2]

theorem power_slope (hy : 1 ≤ y) (hx : x ∈ Icc (4 : ℝ) 18)
    (hx' : x' ∈ Icc (4 : ℝ) 18) :
    |y ^ p x - y ^ p x'| ≤ y ^ ((3 : ℝ)/2) * (log y * κ) * |x-x'| := by
  let g := fun x => y ^ p x
  let g' := fun x => g x * (log y * (κ * (1 / D x)))
  have hy' := zero_lt_one.trans_le hy
  have hlog := Real.log_nonneg hy
  have hk : 0 < κ := by norm_num [κ]
  have hder : ∀ u ∈ Icc (4 : ℝ) 18, HasDerivWithinAt g (g' u) (Icc 4 18) u := by
    intro u hu
    have hp : HasDerivAt p (κ * (1 / D u)) u :=
      ((hasDerivAt_φ (light_support hu).2).const_mul κ).const_add q₀
    simpa only [g, g', Real.rpow_def_of_pos hy'] using
      ((hp.const_mul (log y)).exp.hasDerivWithinAt (s := Icc (4 : ℝ) 18))
  have hb : ∀ u ∈ Icc (4 : ℝ) 18, ‖g' u‖ ≤ y ^ ((3 : ℝ)/2) * (log y * κ) := by
    intro u hu
    have hd := one_le_D_light hu
    have hd' := zero_lt_one.trans_le hd
    have hc : 1 / D u ≤ 1 := (div_le_one hd').mpr hd
    have hp := (p_le_P₀ (light_support hu).2.le).trans P₀_lt.le
    unfold g' g
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy hp)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hk.le hc) hlog)
      (by positivity) (by positivity)
  simpa only [g, Real.norm_eq_abs] using
    (convex_Icc (4 : ℝ) 18).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb hx' hx

theorem damping_derivative_cost (hy : 4 ≤ y) :
    damping y * (1 + κ * log y) ≤ 3 := by
  have hy' : 0 < y := by linarith
  have hl := log_nonneg ((one_le_div (by norm_num : (0 : ℝ) < 4)).mpr hy)
  have h₄ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have he := Real.log_div hy'.ne' (by norm_num : (4 : ℝ) ≠ 0)
  rw [damping, ← inv_pow, inv_mul_le_iff₀ (by positivity)]
  unfold κ
  nlinarith [sq_nonneg (log (y/4))]

theorem Deweighted.weighted_size (h : Deweighted f M) (hy : 1 ≤ y)
    (hx : x ∈ Icc (4 : ℝ) 18) :
    |weighted f y x| ≤ M * y ^ ((3 : ℝ)/2) := by
  have hp := (p_le_P₀ (light_support hx).2.le).trans P₀_lt.le
  have hy' := zero_lt_one.trans_le hy
  rw [weighted, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ p x), mul_comm (y ^ p x)]
  exact mul_le_mul (h.damped_size _ hx) (Real.rpow_le_rpow_of_exponent_le hy hp)
    (by positivity) h.nonneg

theorem Spatial.weighted_holder (h : Spatial f M) (hy : 1 ≤ y)
    (hx : x ∈ Icc (4 : ℝ) 18) (hx' : x' ∈ Icc (4 : ℝ) 18)
    (hν : ν ∈ Icc chartOrder (1/8)) :
    |weighted f y x - weighted f y x'| ≤ 3 * M * y ^ ((3 : ℝ)/2) * |x-x'| ^ ν := by
  have hM := h.nonneg
  have hν₀ : 0 ≤ ν := le_trans (by norm_num [chartOrder]) hν.1
  have hy' := zero_lt_one.trans_le hy
  by_cases hy₄ : 4 ≤ y
  case neg =>
    have hl := (h.lightFamily τ_mem).low y hy' (lt_of_not_ge hy₄)
    rw [hl _ hx, hl _ hx', sub_self, abs_zero]
    positivity
  by_cases hd : |x-x'| ≤ 1
  case neg =>
    have he := (abs_sub _ _).trans (add_le_add
      (h.weighted_size hy hx) (h.weighted_size hy hx'))
    apply he.trans
    have h₁ := Real.one_le_rpow (le_of_not_ge hd) hν₀
    apply le_trans _ (le_mul_of_one_le_right (by positivity) h₁)
    linarith only [show 0 ≤ M * y ^ ((3 : ℝ)/2) by positivity]
  have hd₀ := abs_nonneg (x-x')
  have hd₁ := Real.self_le_rpow_of_le_one hd₀ hd (hν.2.trans (by norm_num))
  have hd₂ := Real.rpow_le_rpow_of_exponent_ge' hd₀ hd hν₀ hν.2
  have hlog := Real.log_nonneg hy
  have hk : 0 ≤ κ := by norm_num [κ]
  have hD := (damping_mem hy₄).1
  have h₁ : |y ^ p x - y ^ p x'| ≤
      y ^ ((3 : ℝ)/2) * (log y * κ) * |x-x'| ^ ν :=
    (power_slope hy hx hx').trans (mul_le_mul_of_nonneg_left hd₁ (by positivity))
  have h₂ : |f y x - f y x'| ≤ M * |x-x'| ^ ν :=
    (h.holder _ hy₄ _ hx _ hx').trans (mul_le_mul_of_nonneg_left hd₂ hM)
  have h₃ : |y ^ p x'| ≤ y ^ ((3 : ℝ)/2) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ y ^ p x')]
    exact Real.rpow_le_rpow_of_exponent_le hy ((p_le_P₀ (light_support hx').2.le).trans P₀_lt.le)
  have he : weighted f y x - weighted f y x' =
      damping y * ((y ^ p x - y ^ p x') * f y x + y ^ p x' * (f y x - f y x')) := by
    simp only [weighted, damped, max_eq_right hy₄]
    ring
  rw [he, abs_mul, abs_of_nonneg hD]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hD)
  rw [abs_mul, abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul h₁ (h.size _ hy₄ _ hx) (abs_nonneg _) (by positivity))
      (mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity))) hD)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (damping_derivative_cost hy₄) hM) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

/-- The endpoint zeros identify extension by zero with truncating the spatial argument. -/
theorem Spatial.light_clamp (h : Spatial f M) (y x : ℝ) :
    light (weighted f y) x =
      (weighted f y (projIcc 4 18 (by norm_num) x) : ℂ) := by
  rcases lt_or_ge x 4 with h₁ | h₁
  · have hn : x ∉ Icc (4 : ℝ) 18 := fun h => h₁.not_ge h.1
    simp [light, hn, projIcc_of_le_left (by norm_num : (4:ℝ) ≤ 18) h₁.le,
      weighted, damped, h.left _ (le_max_left 4 y)]
  rcases le_or_gt x 18 with h₂ | h₂
  · have hx : x ∈ Icc (4 : ℝ) 18 := ⟨h₁,h₂⟩
    simp [light, hx, projIcc_of_mem (by norm_num : (4 : ℝ) ≤ 18) hx]
  · have hn : x ∉ Icc (4 : ℝ) 18 := fun h => h₂.not_ge h.2
    simp [light, hn, projIcc_of_right_le (by norm_num : (4:ℝ) ≤ 18) h₂.le,
      weighted, damped, h.right _ (le_max_left 4 y)]

theorem Spatial.light_holder (h : Spatial f M) (hy : 1 ≤ y) (hν : ν ∈ Icc chartOrder (1/8))
    (x x' : ℝ) : dist (light (weighted f y) x) (light (weighted f y) x') ≤
      3 * M * y ^ ((3 : ℝ)/2) * dist x x' ^ ν := by
  have hM := h.nonneg
  have hy' := zero_lt_one.trans_le hy
  have hν₀ : 0 ≤ ν := le_trans (by norm_num [chartOrder]) hν.1
  rw [h.light_clamp y x, h.light_clamp y x', dist_eq_norm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
  let P := projIcc (4 : ℝ) 18 (by norm_num)
  apply (h.weighted_holder hy (P x).property (P x').property hν).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (Set.abs_projIcc_sub_projIcc (by norm_num)) hν₀)
    (by positivity)

theorem Spatial.light_regular (h : Spatial f M) (hy : 1 ≤ y) :
    Regular (light (weighted f y)) chartOrder (3 * M * y ^ ((3 : ℝ)/2)) := by
  have hM := h.nonneg
  have hy' := zero_lt_one.trans_le hy
  exact ⟨by norm_num [chartOrder], by norm_num [chartOrder], by positivity,
    integrable_light ((h.lightFamily τ_mem).continuous _ hy'),
    h.light_holder hy (by norm_num [chartOrder])⟩

theorem Spatial.regularRows (h : Spatial f M) : RegularRows (weighted f) := by
  intro y hy
  by_cases h₁ : 1 ≤ y
  · exact ⟨_, _, h.light_regular h₁⟩
  have hl := (h.lightFamily τ_mem).low y hy (by linarith)
  have he : light (weighted f y) = 0 := by
    funext x
    rw [h.light_clamp]
    exact Complex.ofReal_eq_zero.mpr (hl _ (projIcc 4 18 (by norm_num) x).property)
  rw [he]
  exact ⟨chartOrder, 0, by norm_num [chartOrder], by norm_num [chartOrder],
    le_rfl, integrable_zero _ _ _, by simp⟩

theorem Spatial.change_size (h : Spatial f M) (hy : 1 ≤ y) (hv : y ≤ v)
    (hv' : v ≤ 2*y) (x : ℝ) :
    ‖(light (weighted f v) - light (weighted f y)) x‖ ≤
      9 * M * y ^ ((3 : ℝ)/2) * log (v/y) ^ ((1 : ℝ)/8) := by
  have hM := h.nonneg
  have hy' := zero_lt_one.trans_le hy
  have hl := (log_ratio_mem hy' hv hv').1
  let u := projIcc (4 : ℝ) 18 (by norm_num) x
  have hp := (p_le_P₀ (light_support u.property).2.le).trans P₀_lt.le
  rw [Pi.sub_apply, h.light_clamp v x, h.light_clamp y x, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  apply (h.weighted_relative hy' hv hv' u.property
    (by norm_num : (1 : ℝ)/8 ∈ Ioc (0 : ℝ) (1/8))).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hy hp) (by positivity)) (by positivity)

theorem two_ratio_power (hy : 1 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y) :
    v ^ ((3 : ℝ)/2) ≤ 3 * y ^ ((3 : ℝ)/2) := by
  have hy' := zero_lt_one.trans_le hy
  have hv₀ := hy'.trans_le hv
  have h₂ : (2:ℝ) ^ ((3 : ℝ)/2) ≤ 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (3:ℝ)/2 * (↑(2:ℕ) : ℝ) = (↑(3:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact (Real.rpow_le_rpow hv₀.le hv' (by norm_num : (0:ℝ) ≤ 3/2)).trans
    ((Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy'.le).le.trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity)))

/-- Interpolate min(C δ^(1/8), C h^(1/8)) in the two variables.
Taking C = 18 avoids any assumptions on mixed increments of the input. -/
theorem interpolate_eighth {a b r B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (h₁ : r ≤ B * a ^ ((1 : ℝ)/8)) (h₂ : r ≤ B * b ^ ((1 : ℝ)/8)) :
    r ≤ B * a ^ chartOrder * b ^ chartOrder := by
  have hn : 0 ≤ chartOrder := by norm_num [chartOrder]
  rw [show (1 : ℝ)/8 = chartOrder + chartOrder by norm_num [chartOrder],
    Real.rpow_add' ha (by norm_num [chartOrder])] at h₁
  rw [show (1 : ℝ)/8 = chartOrder + chartOrder by norm_num [chartOrder],
    Real.rpow_add' hb (by norm_num [chartOrder])] at h₂
  rw [mul_assoc]
  rcases le_total a b with h | h
  · exact h₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha h hn) (by positivity)) hB)
  · exact h₂.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb h hn) (by positivity)) hB)

theorem Spatial.change_regular (h : Spatial f M) (hy : 1 ≤ y) (hv : y ≤ v)
    (hv' : v ≤ 2*y) :
    Regular (light (weighted f v) - light (weighted f y)) chartOrder
      (18 * M * y ^ ((3 : ℝ)/2) * log (v/y) ^ chartOrder) := by
  have hM := h.nonneg
  have hy' := zero_lt_one.trans_le hy
  have hl := (log_ratio_mem hy' hv hv').1
  refine ⟨by norm_num [chartOrder], by norm_num [chartOrder], by positivity,
    (h.light_regular (hy.trans hv)).integral.sub (h.light_regular hy).integral, ?_⟩
  intro x x'
  apply interpolate_eighth hl dist_nonneg (by positivity)
  · apply (dist_le_norm_add_norm _ _).trans
    refine (add_le_add (h.change_size hy hv hv' x) (h.change_size hy hv hv' x')).trans_eq ?_
    ring
  · simp only [Pi.sub_apply]
    apply (dist_sub_sub_le _ _ _ _).trans
    have ha : (1 : ℝ)/8 ∈ Icc chartOrder (1/8) := by norm_num [chartOrder]
    apply le_trans (add_le_add (h.light_holder (hy.trans hv) ha x x') (h.light_holder hy ha x x'))
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (two_ratio_power hy hv hv') hM,
      show 0 ≤ M * y ^ ((3 : ℝ)/2) by positivity]

end Froissart.Rate
