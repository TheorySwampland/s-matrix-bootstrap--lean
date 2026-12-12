module

public import Froissart.RateGlobalLight
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The light bank and each retained heavy moment

All bounds are for arbitrary transfer on the selected bank. The power
P₀ < 3/2 is used before summing the degree-dependent polynomial. The same
moment budget covers the union of active degrees for two nearby energies.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy
open scoped Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

variable {f : ℝ → ℝ → ℝ} {M x y v : ℝ} {k : ℕ}

/-- Uniform coefficient for the real Cauchy density and the difference of two such densities. -/
def bankCost (M : ℝ) : ℝ := (9 * factor chartOrder + 126) * M

theorem bankCost_nonneg (hM : 0 ≤ M) : 0 ≤ bankCost M := by
  have := factor_nonneg chartOrder
  unfold bankCost
  positivity

theorem bank_fixed_bound {g : ℝ → ℂ} {B C : ℝ} (hr : Regular g chartOrder C)
    (hC : C ≤ 18 * B) (hs : ∀ x : ℝ, x ∉ Icc (4 : ℝ) 18 → g x = 0)
    (hg : ∀ x ∈ Icc (4 : ℝ) 18, ‖g x‖ ≤ 9 * B) (e : Bool) (z : ℂ) :
    ‖bank g e z‖ ≤ (9 * factor chartOrder + 126) * B := by
  have hL : (∫ x, ‖g x‖) ≤ 9 * B * 14 := by
    have he : (∫ x in Icc (4 : ℝ) 18, ‖g x‖) = ∫ x, ‖g x‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx, norm_zero])
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := 9 * B) (f := fun x => ‖g x‖)
      (s := Icc (4 : ℝ) 18) isCompact_Icc.measure_lt_top
        (fun x hx => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg x hx)
    rw [he, Real.norm_eq_abs, Real.volume_real_Icc_of_le (by norm_num),
      show (18 : ℝ) - 4 = 14 by norm_num] at hi
    exact (le_abs_self _).trans hi
  apply (hr.bank_bound e z).trans
  have hμ := factor_nonneg chartOrder
  exact (add_le_add (mul_le_mul_of_nonneg_left hC
    (by positivity : 0 ≤ factor chartOrder / 2)) hL).trans_eq (by ring)

theorem Spatial.bank_size (h : Spatial f M) (hy : 1 ≤ y) (e : Bool) (z : ℂ) :
    ‖bank (light (weighted f y)) e z‖ ≤ bankCost M * y ^ ((3 : ℝ)/2) := by
  have hM := h.nonneg
  have hy' := zero_lt_one.trans_le hy
  have hp : 0 ≤ M * y ^ ((3 : ℝ)/2) := by positivity
  unfold bankCost
  rw [mul_assoc]
  refine bank_fixed_bound (h.light_regular hy) (by linarith only [hp])
    (fun x hx => by simp [light, hx]) ?_ e z
  intro x hx
  rw [light, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
  exact (h.weighted_size hy hx).trans (by linarith only [hp])

theorem Spatial.bank_relative (h : Spatial f M) (hy : 1 ≤ y) (hv : y ≤ v)
    (hv' : v ≤ 2*y) (e : Bool) (z : ℂ) :
    dist (bank (light (weighted f v)) e z) (bank (light (weighted f y)) e z) ≤
      bankCost M * y ^ ((3 : ℝ)/2) * log (v/y) ^ chartOrder := by
  have hd := h.change_regular hy hv hv'
  have he := hd.bank_add (h.light_regular hy) e z
  rw [sub_add_cancel] at he
  rw [dist_eq_norm, sub_eq_iff_eq_add.mpr he]
  unfold bankCost
  rw [mul_assoc, mul_assoc (9 * factor chartOrder + 126)]
  refine bank_fixed_bound hd (by exact le_of_eq (by ring))
    (fun x hx => by simp [light, hx]) ?_ e z
  intro x _
  have hM := h.nonneg
  have hy' := zero_lt_one.trans_le hy
  have hl := log_ratio_mem hy' hv hv'
  have he' := Real.rpow_le_rpow_of_exponent_ge' hl.1 hl.2
    (by norm_num [chartOrder] : 0 ≤ chartOrder) (by norm_num [chartOrder] : chartOrder ≤ 1/8)
  apply (h.change_size hy hv hv' x).trans
  exact (mul_le_mul_of_nonneg_left he' (by positivity :
    0 ≤ 9 * M * y ^ ((3 : ℝ)/2))).trans_eq (by ring)

/-- All neighboring degrees have at most eight extra powers of the inverse root. -/
def InBudget (y : ℝ) (k : ℕ) : Prop := (k : ℝ) + 1 ≤ 8 + κ * log y

theorem inBudget_neighbor (hy : 1 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (hk : k ≤ degree v) : InBudget y k := by
  have hy' := zero_lt_one.trans_le hy
  have hlog := (log_ratio_mem hy' hv hv').2
  rw [Real.log_div (hy'.trans_le hv).ne' hy'.ne'] at hlog
  have hc := degree_cap (hy.trans hv)
  unfold InBudget κ
  unfold κ at hc
  linarith only [hlog, hc, show (k : ℝ) ≤ degree v from Nat.cast_le.mpr hk]

theorem inBudget_self (hy : 1 ≤ y) (hk : k ≤ degree y) : InBudget y k :=
  inBudget_neighbor hy le_rfl (by linarith) hk

theorem degree_count (hy : 1 ≤ y) : (degree y : ℝ) + 1 ≤ 9 * y ^ ((1:ℝ)/8) := by
  have h := degree_cap hy
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hy)
    (by norm_num : (0:ℝ) < 1/8)
  have hp := Real.one_le_rpow hy (by norm_num : (0:ℝ) ≤ 1/8)
  unfold κ at h
  linarith

def momentScale : ℝ := 2 / d / (1 - r 18) * (r 4)⁻¹ ^ 8

def momentCost (M : ℝ) : ℝ := 14 * momentScale * M

theorem momentScale_pos : 0 < momentScale := by
  have hd : 0 < d := by norm_num [d]
  have hb : 0 < 1 - r 18 := sub_pos.mpr (r_lt_one (by norm_num [c,d]))
  have hp := r_pos 4
  unfold momentScale
  positivity

theorem momentCost_nonneg (hM : 0 ≤ M) : 0 ≤ momentCost M :=
  mul_nonneg (mul_nonneg (by norm_num) momentScale_pos.le) hM

theorem coefficient_le (hx : x ∈ Icc (4 : ℝ) 18) (k : ℕ) :
    |coefficient k x| ≤ 2 / d / (1 - r 18) * (r x)⁻¹ ^ (k+1) := by
  have hd : 0 < d := by norm_num [d]
  have hp := r_pos x
  have hlt := r_lt_one (light_support hx).2
  have hi := (one_lt_inv₀ hp).mpr hlt
  have h₁ : 0 < (r x)⁻¹ - r x := sub_pos.mpr (hlt.trans hi)
  have h₂ : 0 < 1 - r 18 := sub_pos.mpr (r_lt_one (by norm_num [c,d]))
  have h₃ := sub_nonneg.mpr (pow_le_pow_left₀ hp.le (hlt.trans hi).le (k+1))
  rw [coefficient, abs_of_nonneg (by positivity)]
  exact mul_le_mul
    (div_le_div_of_nonneg_left (by positivity) h₂ (sub_le_sub hi.le (r_light_bounds hx).2))
    (sub_le_self _ (by positivity)) h₃ (by positivity)

theorem matched_moment_power (hy : 1 ≤ y) (hx : x ∈ Icc (4 : ℝ) 18)
    (hk : InBudget y k) :
    y ^ p x * (r x)⁻¹ ^ (k+1) ≤ (r 4)⁻¹ ^ 8 * y ^ ((3:ℝ)/2) := by
  have hy' := zero_lt_one.trans_le hy
  have hp := r_pos x
  have h₀ := r_pos 0
  have h₄ := r_pos 4
  have hi := (one_lt_inv₀ hp).mpr (r_lt_one (light_support hx).2)
  have he : y ^ p x * (r x)⁻¹ ^ (κ * log y) = y ^ P₀ := by
    rw [Real.rpow_def_of_pos hy', Real.rpow_def_of_pos (inv_pos.mpr hp),
      Real.rpow_def_of_pos hy', ← Real.exp_add]
    congr 1
    rw [p, φ, Real.log_div hp.ne' h₀.ne', P₀, one_div, log_inv, log_inv]
    ring
  have hnat : (r x)⁻¹ ^ (k+1) ≤ (r x)⁻¹ ^ (8:ℕ) * (r x)⁻¹ ^ (κ * log y) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((r x)⁻¹) 8,
      ← Real.rpow_add (inv_pos.mpr hp)]
    apply Real.rpow_le_rpow_of_exponent_le hi.le
    unfold InBudget at hk
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hk
  apply le_trans (mul_le_mul_of_nonneg_left hnat (by positivity : 0 ≤ y ^ p x))
  rw [mul_left_comm, he]
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ h₄ (r_light_bounds hx).1) _)
    (Real.rpow_le_rpow_of_exponent_le hy P₀_lt.le) (by positivity) (by positivity)

theorem moment_point (hy : 1 ≤ y) (hx : x ∈ Icc (4 : ℝ) 18) (hk : InBudget y k)
    {u : ℝ} (hM : 0 ≤ M) (hu : |u| ≤ M * y ^ p x) :
    |u * coefficient k x| ≤ momentScale * M * y ^ ((3:ℝ)/2) := by
  have hd : 0 < d := by norm_num [d]
  have h₂ : 0 < 1 - r 18 := sub_pos.mpr (r_lt_one (by norm_num [c,d]))
  have hy' := zero_lt_one.trans_le hy
  rw [abs_mul]
  apply le_trans (mul_le_mul hu (coefficient_le hx k) (abs_nonneg _) (by positivity))
  calc
    _ = 2 / d / (1 - r 18) * M * (y ^ p x * (r x)⁻¹ ^ (k+1)) := by ring
    _ ≤ 2 / d / (1 - r 18) * M * ((r 4)⁻¹ ^ 8 * y ^ ((3 : ℝ)/2)) :=
      mul_le_mul_of_nonneg_left (matched_moment_power hy hx hk) (by positivity)
    _ = _ := by unfold momentScale; ring

theorem moment_bound (hy : 1 ≤ y) (hk : InBudget y k) {σ : ℝ → ℝ}
    (hM : 0 ≤ M) (hσ : ∀ x ∈ Icc (4 : ℝ) 18, |σ x| ≤ M * y ^ p x) :
    |moment σ k| ≤ momentCost M * y ^ ((3:ℝ)/2) := by
  have h (x : ℝ) (hx : x ∈ Ι (4 : ℝ) 18) :
      ‖σ x * coefficient k x‖ ≤ momentScale * M * y ^ ((3:ℝ)/2) := by
    rw [uIoc_of_le (by norm_num : (4:ℝ) ≤ 18)] at hx
    have hx' := Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs]
    exact moment_point hy hx' hk hM (hσ _ hx')
  have hr := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 18 - 4)] at hr
  exact hr.trans_eq (by unfold momentCost; ring)

theorem Deweighted.moment_size (h : Deweighted f M) (hy : 1 ≤ y) (hk : InBudget y k) :
    |moment (weighted f y) k| ≤ momentCost M * y ^ ((3:ℝ)/2) := by
  apply moment_bound hy hk h.nonneg
  intro x hx
  have hy' := zero_lt_one.trans_le hy
  rw [weighted, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ p x), mul_comm (y ^ p x)]
  exact mul_le_mul_of_nonneg_right (h.damped_size y hx) (by positivity)

theorem Deweighted.moment_relative (h : Deweighted f M) (hy : 1 ≤ y) (hv : y ≤ v)
    (hv' : v ≤ 2*y) (hk : InBudget y k) :
    |moment (weighted f v) k - moment (weighted f y) k| ≤
      9 * (momentCost M * y ^ ((3:ℝ)/2)) * log (v/y) ^ chartOrder := by
  have hy' := zero_lt_one.trans_le hy
  have hv₀ := hy'.trans_le hv
  have hl := (log_ratio_mem hy' hv hv').1
  have hM := h.nonneg
  have hi (u : ℝ) (hu : 0 < u) : IntervalIntegrable
      (fun x => weighted f u x * coefficient k x) volume 4 18 :=
    (((h.lightFamily τ_mem).continuous u hu).mul
      (continuousOn_coefficient k)).intervalIntegrable_of_Icc (by norm_num)
  have he : moment (weighted f v) k - moment (weighted f y) k =
      moment (fun x => weighted f v x - weighted f y x) k := by
    unfold moment
    rw [← intervalIntegral.integral_sub (hi v hv₀) (hi y hy')]
    simp only [sub_mul]
  rw [he]
  have hr (x : ℝ) (hx : x ∈ Icc (4 : ℝ) 18) : |weighted f v x - weighted f y x| ≤
      9 * M * log (v/y) ^ chartOrder * y ^ p x :=
    (h.weighted_relative hy' hv hv' hx
      (by norm_num [chartOrder] : chartOrder ∈ Ioc (0:ℝ) (1/8))).trans_eq (by ring)
  apply le_trans (moment_bound hy hk (σ := fun x => weighted f v x - weighted f y x)
    (by positivity) hr)
  exact le_of_eq (by unfold momentCost; ring)

end Froissart.Rate
