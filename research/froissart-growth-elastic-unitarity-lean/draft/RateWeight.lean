module

public import Froissart.RateInterpolation
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The manuscript weight gives the required row regularity

On y ≥ 4 use the exact variable power and the inverse-square logarithmic
factor. The deweighted input is evaluated at max(4,y), with zero endpoint
value, to allow the energy comparison to cross the threshold.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Rate

/-- Only the sup norm and the separate energy modulus are needed here.
The spatial and rectangular seminorms enter other parts of the reconstruction. -/
structure Deweighted (f : ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  continuous : ∀ y : ℝ, 4 ≤ y → ContinuousOn (f y) (Icc 4 18)
  zero : ∀ x ∈ Icc (4 : ℝ) 18, f 4 x = 0
  size : ∀ y : ℝ, 4 ≤ y → ∀ x ∈ Icc (4 : ℝ) 18, |f y x| ≤ M
  relative : ∀ y : ℝ, 4 ≤ y → ∀ v : ℝ, y ≤ v → v ≤ 2 * y →
    ∀ x ∈ Icc (4 : ℝ) 18, |f v x - f y x| ≤ M * log (v / y) ^ ((1:ℝ) / 8)

def damping (y : ℝ) : ℝ := ((1 + log (y / 4))⁻¹)^2

def damped (f : ℝ → ℝ → ℝ) (y x : ℝ) : ℝ :=
  damping (max 4 y) * f (max 4 y) x

def weighted (f : ℝ → ℝ → ℝ) (y x : ℝ) : ℝ := y ^ p x * damped f y x

variable {s t x y v a ν M : ℝ} {f : ℝ → ℝ → ℝ}

theorem weighted_eq (f : ℝ → ℝ → ℝ) (hy : 4 ≤ y) (x : ℝ) :
    weighted f y x = y ^ p x * ((1 + log (y / 4))⁻¹)^2 * f y x := by
  rw [weighted, damped, max_eq_right hy, damping, mul_assoc]

theorem damping_mem (hy : 4 ≤ y) : damping y ∈ Icc (0 : ℝ) 1 := by
  have hl := log_nonneg ((one_le_div (by norm_num : (0 : ℝ) < 4)).mpr hy)
  exact ⟨sq_nonneg _, pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hl))⟩

theorem damping_difference (hy : 4 ≤ y) (hv : y ≤ v) :
    |damping v - damping y| ≤ 2 * log (v / y) := by
  let A := 1 + log (y / 4)
  let B := 1 + log (v / 4)
  have hy' : 0 < y := by linarith
  have hv' := hy'.trans_le hv
  have hA : 1 ≤ A := le_add_of_nonneg_right
    (log_nonneg ((one_le_div (by norm_num : (0 : ℝ) < 4)).mpr hy))
  have hAB : A ≤ B := add_le_add le_rfl
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hv (by norm_num)))
  have hB := hA.trans hAB
  have hA' := zero_lt_one.trans_le hA
  have hB' := zero_lt_one.trans_le hB
  have hle : B⁻¹ ≤ A⁻¹ := inv_anti₀ hA' hAB
  have he : B - A = log (v / y) := by
    unfold A B
    rw [Real.log_div hv'.ne' (by norm_num : (4 : ℝ) ≠ 0),
      Real.log_div hy'.ne' (by norm_num : (4 : ℝ) ≠ 0), Real.log_div hv'.ne' hy'.ne']
    ring
  have hdiff : A⁻¹ - B⁻¹ ≤ log (v / y) := by
    rw [inv_sub_inv hA'.ne' hB'.ne', ← he]
    exact div_le_self (sub_nonneg.mpr hAB) (one_le_mul_of_one_le_of_one_le hA hB)
  change |B⁻¹ ^ 2 - A⁻¹ ^ 2| ≤ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (pow_le_pow_left₀ (by positivity) hle 2)), sq_sub_sq]
  exact mul_le_mul (by linarith [inv_le_one_of_one_le₀ hA, inv_le_one_of_one_le₀ hB])
    hdiff (sub_nonneg.mpr hle) (by norm_num)

/-- Clamping both energies to the physical half-line never expands the log distance. -/
theorem clamped_ratio (hy : 0 < y) (hv : y ≤ v) :
    max 4 v / max 4 y ≤ v / y := by
  by_cases h : 4 ≤ v
  · rw [max_eq_right h]
    exact div_le_div_of_nonneg_left (hy.trans_le hv).le hy (le_max_right _ _)
  · rw [max_eq_left (le_of_not_ge h), max_eq_left (hv.trans (le_of_not_ge h))]
    simpa using (one_le_div hy).mpr hv

theorem Deweighted.damped_size (h : Deweighted f M) (y : ℝ) (hx : x ∈ Icc (4 : ℝ) 18) :
    |damped f y x| ≤ M := by
  have hy : 4 ≤ max 4 y := le_max_left _ _
  rw [damped, abs_mul, abs_of_nonneg (damping_mem hy).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (damping_mem hy).2).trans (h.size _ hy x hx)

theorem Deweighted.damped_relative (h : Deweighted f M) (hy : 0 < y) (hv : y ≤ v)
    (hv' : v ≤ 2*y) (hx : x ∈ Icc (4 : ℝ) 18) (hν : ν ∈ Ioc (0 : ℝ) (1/8)) :
    |damped f v x - damped f y x| ≤ 3 * M * log (v/y) ^ ν := by
  let a := max 4 y
  let b := max 4 v
  have ha : 4 ≤ a := le_max_left _ _
  have ha' : 0 < a := by linarith
  have hab : a ≤ b := max_le_max le_rfl hv
  have hb := ha.trans hab
  have hba : b / a ≤ v / y := clamped_ratio hy hv
  have hba' : b ≤ 2*a := (div_le_iff₀ ha').mp (hba.trans ((div_le_iff₀ hy).mpr hv'))
  have hla := log_ratio_mem ha' hab hba'
  have hly := log_ratio_mem hy hv hv'
  have hl : log (b / a) ≤ log (v / y) := Real.log_le_log
    (div_pos (ha'.trans_le hab) ha') hba
  have hμ : log (b/a) ^ ((1 : ℝ)/8) ≤ log (v/y) ^ ν := by
    apply le_trans (Real.rpow_le_rpow hla.1 hl (by norm_num : (0 : ℝ) ≤ 1 / 8))
    exact Real.rpow_le_rpow_of_exponent_ge' hly.1 hly.2 hν.1.le hν.2
  have hD : |damping b - damping a| ≤ 2 * log (v / y) ^ ν := by
    apply (damping_difference ha hab).trans
    exact mul_le_mul_of_nonneg_left (hl.trans (Real.self_le_rpow_of_le_one hly.1 hly.2
      (by linarith [hν.2] : ν ≤ 1))) (by norm_num)
  have hF : |f b x - f a x| ≤ M * log (v/y) ^ ν :=
    (h.relative _ ha _ hab hba' x hx).trans (mul_le_mul_of_nonneg_left hμ h.nonneg)
  have he : damped f v x - damped f y x =
      (damping b - damping a) * f b x + damping a * (f b x - f a x) := by
    change damping b * f b x - damping a * f a x = _
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (damping_mem ha).1]
  have hpow := Real.rpow_nonneg hly.1 ν
  apply le_trans (add_le_add (mul_le_mul hD (h.size _ hb x hx) (abs_nonneg _) (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg _) (damping_mem ha).2).trans hF))
  exact le_of_eq (by ring)

theorem p_light (hx : x ∈ Icc (4 : ℝ) 18) : p x ∈ Icc (0 : ℝ) 2 := by
  have hxc := (light_support hx).2
  have hr : r 0 ≤ r x := r_strictMono.monotoneOn (by norm_num [c,d]) hxc
    (by linarith [hx.1])
  have hφ : 0 ≤ φ x := Real.log_nonneg ((one_le_div (r_pos _)).mpr hr)
  refine ⟨?_, (p_le_P₀ hxc.le).trans (P₀_lt.le.trans (by norm_num))⟩
  exact add_nonneg (by norm_num [q₀]) (mul_nonneg (by norm_num [κ]) hφ)

/-- Uniform variation of the variable power over a dyadic energy interval. -/
theorem ratio_power (ha : a ∈ Icc (1 : ℝ) 2) (hx : x ∈ Icc (4 : ℝ) 18) :
    |a ^ p x - 1| ≤ 6 * log a := by
  have ha' := zero_lt_one.trans_le ha.1
  have hl := log_nonneg ha.1
  have hp := p_light hx
  have hpow : a ^ p x ≤ a ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le ha.1 hp.2
  have hd : a - 1 ≤ 2 * log a := by
    calc
      _ = a * (1 - a⁻¹) := by rw [mul_sub, mul_one, mul_inv_cancel₀ ha'.ne']
      _ ≤ a * log a := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ha') ha'.le
      _ ≤ _ := mul_le_mul_of_nonneg_right ha.2 hl
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow ha.1 hp.1))]
  calc
    _ ≤ a ^ 2 - 1 := sub_le_sub hpow le_rfl
    _ = (a+1) * (a-1) := by ring
    _ ≤ 3 * (2 * log a) :=
      mul_le_mul (by linarith [ha.2]) hd (sub_nonneg.mpr ha.1) (by norm_num)
    _ = _ := by ring

theorem Deweighted.weighted_relative (h : Deweighted f M) (hy : 0 < y)
    (hv : y ≤ v) (hv' : v ≤ 2*y) (hx : x ∈ Icc (4 : ℝ) 18)
    (hν : ν ∈ Ioc (0 : ℝ) (1/8)) :
    |weighted f v x - weighted f y x| ≤ 9 * M * y ^ p x * log (v/y) ^ ν := by
  have hv₀ := hy.trans_le hv
  have hl := log_ratio_mem hy hv hv'
  have hP : |(v / y) ^ p x - 1| ≤ 6 * log (v / y) ^ ν := by
    apply le_trans (ratio_power ⟨(one_le_div hy).mpr hv, (div_le_iff₀ hy).mpr hv'⟩ hx)
    exact mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one hl.1 hl.2 (by linarith [hν.2] : ν ≤ 1)) (by norm_num)
  have hscale : v ^ p x = y ^ p x * ((v/y) ^ p x) := by
    rw [← Real.mul_rpow hy.le (by positivity), mul_div_cancel₀ _ hy.ne']
  have he : weighted f v x - weighted f y x =
      y ^ p x * (((v/y) ^ p x - 1) * damped f v x + (damped f v x - damped f y x)) := by
    rw [weighted, weighted, hscale]
    ring
  have hpow := Real.rpow_nonneg hl.1 ν
  have hbase := Real.rpow_nonneg hy.le (p x)
  rw [he, abs_mul, abs_of_nonneg hbase]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hbase)
  rw [abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hP (h.damped_size v hx) (abs_nonneg _) (by positivity))
    (h.damped_relative hy hv hv' hx hν)) hbase)
  exact le_of_eq (by ring)

theorem p_continuousOn_light : ContinuousOn p (Icc 4 18) := by
  have hφ : ContinuousOn φ (Icc 4 18) :=
    (continuousOn_φ (a := 18) (by norm_num [c,d])).mono (Icc_subset_Icc (by norm_num) le_rfl)
  exact continuousOn_const.add (continuousOn_const.mul hφ)

/-- The exact deweighting in the manuscript gives the relative exponent
used by the direct and crossed estimates. -/
theorem Deweighted.lightFamily (h : Deweighted f M) (ht : t ∈ Icc 0 2) :
    LightFamily (weighted f) (1 - p t) (9 * M) := by
  have ht' := p_cap ht
  have hν : 1 - p t ∈ Ioc (0 : ℝ) (1/8) :=
    ⟨sub_pos.mpr ht'.2, by have := ht'.1; unfold q₀ at this; linarith⟩
  have hM := h.nonneg
  refine ⟨⟨hν.1, hν.2.trans (by norm_num)⟩, by positivity, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : ContinuousOn (fun x => y ^ p x) (Icc 4 18) :=
      continuousOn_const.rpow p_continuousOn_light (fun _ _ => Or.inl hy.ne')
    exact hy'.mul (continuousOn_const.mul (h.continuous (max 4 y) (le_max_left _ _)))
  · intro y _ hy x hx
    rw [weighted, damped, max_eq_left hy.le, h.zero x hx, mul_zero, mul_zero]
  · intro y hy x hx
    have hp := Real.rpow_nonneg (zero_le_one.trans hy) (p x)
    rw [weighted, abs_mul, abs_of_nonneg hp, mul_comm (y ^ p x)]
    exact mul_le_mul_of_nonneg_right ((h.damped_size y hx).trans (by linarith)) hp
  · intro y hy v hv hv' x hx
    exact h.weighted_relative (zero_lt_one.trans_le hy) hv hv' hx hν

end Froissart.Rate
