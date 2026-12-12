module

public import Froissart.ScalarOperator
public import Froissart.Orthogonal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The S projection of a twice-subtracted row

The transfer-averaged kernel is written as a positive integral. This keeps
the quadratic zero at threshold and the inverse-cubic energy envelope visible.
-/

@[expose] public section

noncomputable section

namespace Froissart.Scalar.Subtraction

open Filter MeasureTheory Set
open scoped Interval Topology

/-- Twice-subtracted Cauchy kernel, evaluated only at physical transfer here. -/
def kernel (y t : ℝ) := t ^ 2 / (y ^ 2 * (y - t))

def integrand (a y θ : ℝ) := θ ^ 2 / (1 + a * θ / y)

def moment (a y : ℝ) := ∫ θ in (0 : ℝ)..1, integrand a y θ

def J₂ (a y : ℝ) := (a ^ 2 / y ^ 3) * moment a y

variable {a a' y : ℝ}

theorem kernel_subtracted (hy : 0 < y) {t : ℝ} (ht : t ≤ 0) :
    kernel y t = (y - t)⁻¹ - y⁻¹ - t / y ^ 2 := by
  have h : 0 < y - t := by linarith
  unfold kernel
  field_simp
  ring

theorem kernel_neg (ha : 0 ≤ a) (hy : 0 < y) {θ : ℝ} (hθ : 0 ≤ θ) :
    kernel y (-a * θ) = a ^ 2 / y ^ 3 * integrand a y θ := by
  have h : 0 < y + a * θ := by positivity
  have h' : 0 < 1 + a * θ / y := by positivity
  unfold kernel integrand
  rw [neg_mul, sub_neg_eq_add]
  field_simp

theorem intervalIntegrable_moment (ha : 0 ≤ a) (hy : 0 < y) :
    IntervalIntegrable (integrand a y) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have h : ∀ θ ∈ Icc (0 : ℝ) 1, 1 + a * θ / y ≠ 0 := fun θ hθ ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg ha hθ.1) hy.le)).ne'
  unfold integrand
  exact (by fun_prop : ContinuousOn (fun θ : ℝ ↦ θ ^ 2) (Icc 0 1)).div (by fun_prop) h

theorem kernel_integral (ha : 0 ≤ a) (hy : 0 < y) :
    (∫ t in -a..0, kernel y t) = a * J₂ a y := by
  have h := intervalIntegral.mul_integral_comp_mul_left (f := kernel y) (a := 0) (b := 1) (-a)
  rw [mul_zero, mul_one, intervalIntegral.integral_symm (-a) 0, neg_mul, neg_inj] at h
  rw [← h, J₂, moment, ← intervalIntegral.integral_const_mul (a ^ 2 / y ^ 3)]
  refine congrArg (a * ·) (intervalIntegral.integral_congr fun θ hθ ↦ ?_)
  rw [uIcc_of_le zero_le_one] at hθ
  exact kernel_neg ha hy hθ.1

theorem paired_integral (ha : 0 ≤ a) (hy : 0 < y) :
    (∫ t in -a..0, kernel y t + kernel y (-a - t)) = 2 * a * J₂ a y := by
  have h₁ : IntervalIntegrable (kernel y) volume (-a) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (neg_nonpos.mpr ha)]
    unfold kernel
    refine (by fun_prop : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Icc (-a) 0)).div (by fun_prop) ?_
    intro t ht
    exact mul_ne_zero (pow_ne_zero _ hy.ne') (by linarith [ht.2])
  have h₂ : IntervalIntegrable (fun t ↦ kernel y (-a - t)) volume (-a) 0 := by
    simpa using (h₁.comp_sub_left (-a)).symm
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_comp_sub_left (kernel y) (-a),
    sub_zero, sub_self, kernel_integral ha hy]
  ring

theorem J₂_log (ha : 0 < a) (hy : 0 < y) :
    J₂ a y = Real.log (1 + a / y) / a - 1 / y + a / (2 * y ^ 2) := by
  have hh : -a ≤ 0 := by linarith
  have hh' : IntervalIntegrable (fun t ↦ (y - t)⁻¹) volume (-a) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ by
      change y - t ≠ 0
      linarith [ht.2]
  have hi : IntervalIntegrable (fun t ↦ t / y ^ 2) volume (-a) 0 :=
    (show Continuous (fun t : ℝ ↦ t / y ^ 2) by fun_prop).intervalIntegrable _ _
  have he : (∫ t in -a..0, kernel y t) =
      (∫ t in -a..0, (y - t)⁻¹ - y⁻¹ - t / y ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hh] at ht
    exact kernel_subtracted hy ht.2
  rw [kernel_integral ha.le hy, intervalIntegral.integral_sub (hh'.sub intervalIntegrable_const) hi,
    intervalIntegral.integral_sub hh' intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_div, integral_id,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x⁻¹) y, sub_zero, sub_neg_eq_add,
    integral_inv_of_pos hy (by positivity),
    show (y + a) / y = 1 + a / y by rw [add_div, div_self hy.ne'] ] at he
  apply mul_left_cancel₀ ha.ne'
  rw [he]
  field_simp
  ring

theorem moment_bounds (ha : 0 ≤ a) (hy : 0 < y) :
    (1 / 3 : ℝ) / (1 + a / y) ≤ moment a y ∧ moment a y ≤ 1 / 3 := by
  have hp : (∫ θ in (0 : ℝ)..1, θ ^ 2) = 1 / 3 := by
    rw [integral_pow]
    norm_num
  have hi := (show Continuous (fun θ : ℝ ↦ θ ^ 2) by fun_prop).intervalIntegrable 0 1 (μ := volume)
  unfold moment
  constructor
  · rw [← hp, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on zero_le_one (hi.div_const _)
      (intervalIntegrable_moment ha hy) fun θ hθ ↦ ?_
    have h : 0 ≤ a * θ / y := div_nonneg (mul_nonneg ha hθ.1) hy.le
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith)
      (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha hθ.2) hy.le))
  · rw [← hp]
    refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_moment ha hy) hi
      fun θ hθ ↦ ?_
    exact div_le_self (sq_nonneg _)
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg ha hθ.1) hy.le))

theorem J₂_bounds (ha : 0 ≤ a) (hy : 0 < y) :
    a ^ 2 / (3 * y ^ 2 * (y + a)) ≤ J₂ a y ∧ J₂ a y ≤ a ^ 2 / (3 * y ^ 3) := by
  obtain ⟨h,h'⟩ := moment_bounds ha hy
  have hp : 0 ≤ a ^ 2 / y ^ 3 := by positivity
  have hu : 0 < 1 + a / y := by positivity
  have hv : 0 < y + a := by positivity
  unfold J₂
  constructor
  · exact (show a ^ 2 / (3 * y ^ 2 * (y + a)) =
      a ^ 2 / y ^ 3 * ((1 / 3 : ℝ) / (1 + a / y)) by field_simp).le.trans
      (mul_le_mul_of_nonneg_left h hp)
  · exact (mul_le_mul_of_nonneg_left h' hp).trans_eq (by ring)

@[simp] theorem J₂_zero (y : ℝ) : J₂ 0 y = 0 := by simp [J₂]

theorem J₂_tendsto (hy : 0 < y) : Tendsto (fun a ↦ J₂ a y) (𝓝[≥] 0) (𝓝 0) := by
  have hu : Tendsto (fun a : ℝ ↦ a ^ 2 / (3 * y ^ 3)) (𝓝[≥] 0) (𝓝 0) := by
    simpa using ((show Continuous fun a : ℝ ↦ a ^ 2 / (3 * y ^ 3) by fun_prop).continuousWithinAt
      (s := Ici 0) (x := 0)).tendsto
  refine squeeze_zero' ?_ ?_ hu
  · refine eventually_mem_nhdsWithin.mono fun a ha ↦ ?_
    have h : 0 ≤ a := ha
    exact (show 0 ≤ a ^ 2 / (3 * y ^ 2 * (y + a)) by positivity).trans
      (J₂_bounds h hy).1
  exact eventually_mem_nhdsWithin.mono fun a ha ↦ (J₂_bounds ha hy).2

theorem moment_diff (ha : 0 ≤ a) (ha' : 0 ≤ a') (hy : 0 < y) :
    |moment a y - moment a' y| ≤ |a - a'| / (4 * y) := by
  let M : ℝ → ℝ := fun θ ↦ (|a - a'| / y) * θ ^ 3
  have hi : IntervalIntegrable M volume 0 1 :=
    (show Continuous M by unfold M; fun_prop).intervalIntegrable _ _
  have hb : ∀ θ ∈ Icc (0 : ℝ) 1, ‖integrand a y θ - integrand a' y θ‖ ≤ M θ := by
    intro θ hθ
    have ht := hθ.1
    let p := 1 + a * θ / y
    let q := 1 + a' * θ / y
    have hp : 1 ≤ p := le_add_of_nonneg_right (by positivity)
    have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
    have hprod := one_le_mul_of_one_le_of_one_le hp hq
    have hr : 0 < p := zero_lt_one.trans_le hp
    have hr' : 0 < q := zero_lt_one.trans_le hq
    have he : integrand a y θ - integrand a' y θ =
        ((a' - a) / y * θ ^ 3) / (p * q) := by
      change θ ^ 2 / p - θ ^ 2 / q = _
      field_simp
      unfold p q
      field_simp
      ring
    rw [Real.norm_eq_abs, he, abs_div, abs_of_pos (mul_pos hr hr'), abs_mul, abs_div,
      abs_sub_comm, abs_of_pos hy, abs_of_nonneg (pow_nonneg ht _)]
    exact div_le_self (by positivity) hprod
  have h := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun θ hθ ↦ hb θ ⟨hθ.1.le, hθ.2⟩) hi
  unfold M at h
  rw [intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_sub (intervalIntegrable_moment ha hy) (intervalIntegrable_moment ha' hy),
    Real.norm_eq_abs] at h
  exact h.trans_eq (by norm_num; ring)

theorem normalized_identity {s : ℝ} (hs : 4 ≤ s) (y : ℝ) :
    let v := Real.sqrt ((s - 4) / s)
    v ^ 2 * (s * v * (s - 4) / y ^ 3 * moment (s - 4) y) = v * J₂ (s - 4) y := by
  have hs' : 0 < s := by linarith
  dsimp only
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hs) hs'.le), J₂]
  by_cases hy : y = 0
  · simp [hy]
  field_simp

end Froissart.Scalar.Subtraction

/-!
## Integrating the normalized row on the unbounded spectral interval

Only measurability of evaluation at each fixed s is used. This avoids an
assumption of strong measurability into a nonseparable Hölder space.
-/

namespace Froissart.Scalar.Subtraction

open BoundedHolder Filter MeasureTheory Set

theorem moment_continuous {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun y : ℝ ↦ moment a y) (Ioi 0) := by
  have hL : LipschitzOnWith 1 (fun r : ℝ ↦ moment r 1) (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (moment_diff hx hy zero_lt_one).trans (div_le_self (abs_nonneg _) (by norm_num))
  have hh : ContinuousOn (fun y : ℝ ↦ a / y) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hy ↦ (mem_Ioi.mp hy).ne')
  have hm : MapsTo (fun y : ℝ ↦ a / y) (Ioi 0) (Ici 0) :=
    fun _ hy ↦ div_nonneg ha (mem_Ioi.mp hy).le
  refine (hL.continuousOn.comp hh hm).congr fun y _ ↦ ?_
  change moment a y = moment (a / y) 1
  unfold moment integrand
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- Separate sup and Hölder controls, to retain the exact constants after multiplication. -/
def Both (D : Window) (f : Band D.H → ℝ) (A K : ℝ) : Prop :=
  (∀ s, ‖f s‖ ≤ A) ∧ ∀ s t, dist (f s) (f t) ≤ K * dist s t ^ D.μ.val

private theorem Both.mul {D : Window} {f g : Band D.H → ℝ} {A B K L : ℝ}
    (hf : Both D f A K) (hg : Both D g B L) :
    Both D (fun s ↦ f s * g s) (A * B) (K * B + A * L) := by
  constructor
  · intro s
    rw [norm_mul]
    exact mul_le_mul (hf.1 s) (hg.1 s) (norm_nonneg _) ((norm_nonneg _).trans (hf.1 s))
  intro s t
  rw [dist_eq_norm, show f s * g s - f t * g t =
    (f s - f t) * g s + f t * (g s - g t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← dist_eq_norm, ← dist_eq_norm]
  exact (add_le_add
    (mul_le_mul (hf.2 s t) (hg.1 s) (norm_nonneg _) (dist_nonneg.trans (hf.2 s t)))
    (mul_le_mul (hf.1 t) (hg.2 s t) dist_nonneg ((norm_nonneg _).trans (hf.1 t)))).trans_eq
    (by ring)

private theorem Both.div {D : Window} {f : Band D.H → ℝ} {A K c : ℝ}
    (hf : Both D f A K) (hc : 0 ≤ c) :
    Both D (fun s ↦ f s / c) (A / c) (K / c) := by
  constructor
  · intro s
    rw [norm_div, Real.norm_of_nonneg hc]
    exact div_le_div_of_nonneg_right (hf.1 s) hc
  intro s t
  rw [dist_eq_norm, ← sub_div, norm_div, Real.norm_of_nonneg hc, ← dist_eq_norm]
  exact (div_le_div_of_nonneg_right (hf.2 s t) hc).trans_eq (by ring)

variable (D : Window)

private theorem band_dist (s t : Band D.H) :
    dist s t ≤ D.H * dist s t ^ D.μ.val := by
  have hh := D.hH
  rcases le_total (dist s t) 1 with h|h
  · exact (show dist s t ≤ dist s t ^ D.μ.val by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        dist_nonneg h D.μ.property.1.le D.μ.property.2.le).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
  refine le_trans ?_ (le_mul_of_one_le_right (by linarith : 0 ≤ D.H)
    (Real.one_le_rpow h D.μ.property.1.le))
  change dist s.val t.val ≤ D.H
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [s.property.1, s.property.2, t.property.1, t.property.2]

def factor (s : Band D.H) := s.val * Window.speed s.val * (s.val - 4)

private theorem both_factor : Both D (factor D) (D.H ^ 2) (3 * D.H ^ 2) := by
  have h₁ : Both D (fun s ↦ s.val) D.H D.H := by
    refine ⟨fun s ↦ ?_, band_dist D⟩
    rw [Real.norm_of_nonneg (by linarith [s.property.1] : 0 ≤ s.val)]
    exact s.property.2
  have h₂ : Both D (fun s ↦ Window.speed s.val) 1 1 := by
    constructor
    · intro s
      rw [Real.norm_of_nonneg (Window.speed_bounds _).1]
      exact (Window.speed_bounds _).2
    intro s t
    rw [one_mul]
    exact D.speed_holder _ _
  have h₃ : Both D (fun s ↦ s.val - 4) D.H D.H := by
    constructor
    · intro s
      rw [Real.norm_of_nonneg (sub_nonneg.mpr s.property.1)]
      linarith [s.property.2]
    intro s t
    rw [dist_sub_right]
    exact band_dist D s t
  convert (h₁.mul h₂).mul h₃ using 1 <;> first | rfl | ring

private theorem both_moment {y : ℝ} (hy : 1 ≤ y) :
    Both D (fun s ↦ moment (s.val - 4) y) (1 / 3) (D.H / 4) := by
  have hy' : 0 < y := by linarith
  constructor
  · intro s
    have ha := sub_nonneg.mpr s.property.1
    obtain ⟨hl, hu⟩ := moment_bounds ha hy'
    rwa [Real.norm_of_nonneg ((show 0 ≤ (1 / 3 : ℝ) / (1 + (s.val - 4) / y) by positivity).trans hl)]
  intro s t
  rw [Real.dist_eq]
  refine (moment_diff (sub_nonneg.mpr s.property.1) (sub_nonneg.mpr t.property.1) hy').trans ?_
  rw [sub_sub_sub_cancel_right]
  have hb : |s.val - t.val| ≤ D.H * dist s t ^ D.μ.val := by
    rw [← Real.dist_eq]
    exact band_dist D s t
  exact ((div_le_div_of_nonneg_right hb (by positivity : 0 ≤ 4 * y)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hb) (by norm_num : (0 : ℝ) < 4)
      (by linarith))).trans_eq (by ring)

/-- The normalized integrand, defined also at s = 4. -/
def row (σ : ℝ → D.Data) (y : ℝ) (s : Band D.H) :=
  value (σ y) s * (factor D s * moment (s.val - 4) y) / (Real.pi * y ^ 3)

/-- Constants before integrating the y^(p-3) envelope. -/
def supFactor (M : ℝ) := M * D.H ^ 2 / Real.pi / 3
def seminormFactor (M : ℝ) := M * D.H ^ 2 / Real.pi * (4 / 3 + D.H / 4)

private theorem both_row {M p y : ℝ} (σ : ℝ → D.Data) (hy : 1 ≤ y)
    (hσ : ‖σ y‖ ≤ M * y ^ p) :
    Both D (row D σ y) (supFactor D M * y ^ (p - 3))
      (seminormFactor D M * y ^ (p - 3)) := by
  have hy' : 0 < y := by linarith
  have h₁ : Both D (value (σ y)) (M * y ^ p) (M * y ^ p) :=
    ⟨fun s ↦ (norm_value_le _ s).trans hσ, fun s t ↦ (dist_value_le _ s t).trans
      (mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg dist_nonneg _))⟩
  have he : y ^ (p - 3) = y ^ p / y ^ (3 : ℕ) := by
    rw [Real.rpow_sub hy', show y ^ (3 : ℝ) = y ^ (3 : ℕ) by norm_cast]
  rw [he]
  unfold supFactor seminormFactor
  convert (h₁.mul ((both_factor D).mul (both_moment D hy))).div
    (show 0 ≤ Real.pi * y ^ 3 by positivity) using 1 <;> first | rfl | ring

variable {D} {Y p M : ℝ} {σ : ℝ → D.Data}

/-- Hypotheses for the low-energy row, allowing growth of order p < 2. -/
structure RowBound (σ : ℝ → D.Data) (Y p M : ℝ) : Prop where
  start : 1 ≤ Y
  growth : p < 2
  nonneg : 0 ≤ M
  bound : ∀ y, Y < y → ‖σ y‖ ≤ M * y ^ p
  measurable : ∀ s : Band D.H,
    AEStronglyMeasurable (fun y ↦ value (σ y) s) (volume.restrict (Ioi Y))

namespace RowBound

private theorem coeff_bound (h : RowBound σ Y p M) :
    ∀ᵐ y ∂volume.restrict (Ioi Y), Both D (row D σ y)
      (supFactor D M * y ^ (p - 3)) (seminormFactor D M * y ^ (p - 3)) := by
  exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦
    both_row D σ (h.start.trans (mem_Ioi.mp hy).le) (h.bound y hy)

private theorem envelope_integrable (h : RowBound σ Y p M) :
    Integrable (fun y : ℝ ↦ y ^ (p - 3)) (volume.restrict (Ioi Y)) :=
  integrableOn_Ioi_rpow_of_lt (by linarith [h.growth]) (by linarith [h.start])

theorem row_integrable (h : RowBound σ Y p M) (s : Band D.H) :
    IntegrableOn (fun y ↦ row D σ y s) (Ioi Y) := by
  have hc : ContinuousOn (fun y ↦ moment (s.val - 4) y) (Ioi Y) :=
    (moment_continuous (sub_nonneg.mpr s.property.1)).mono
      (Ioi_subset_Ioi (by linarith [h.start]))
  have hm : AEStronglyMeasurable (fun y ↦ factor D s * moment (s.val - 4) y)
      (volume.restrict (Ioi Y)) :=
    (continuousOn_const.mul hc).aestronglyMeasurable measurableSet_Ioi
  have hd : Continuous (fun y : ℝ ↦ Real.pi * y ^ 3) := by fun_prop
  exact (h.envelope_integrable.const_mul (supFactor D M)).mono'
    (((h.measurable s).mul hm).div₀ hd.aestronglyMeasurable)
    (h.coeff_bound.mono fun _ hy ↦ hy.1 s)

private theorem integral_coeff (h : RowBound σ Y p M) :
    ∫ y in Ioi Y, y ^ (p - 3) = Y ^ (p - 2) / (2 - p) := by
  rw [integral_Ioi_rpow_of_lt (by linarith [h.growth] : p - 3 < -1)
    (by linarith [h.start] : 0 < Y), show p - 3 + 1 = p - 2 by ring,
    show 2 - p = -(p - 2) by ring, div_neg, neg_div]

theorem integrated (h : RowBound σ Y p M) :
    Both D (fun s ↦ ∫ y in Ioi Y, row D σ y s)
      (supFactor D M * (Y ^ (p - 2) / (2 - p)))
      (seminormFactor D M * (Y ^ (p - 2) / (2 - p))) := by
  rw [← h.integral_coeff]
  constructor
  · intro s
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (h.envelope_integrable.const_mul _)
      (h.coeff_bound.mono fun _ hy ↦ hy.1 s)
  intro s t
  rw [dist_eq_norm, ← integral_sub (h.row_integrable s) (h.row_integrable t),
      ← integral_const_mul, ← integral_mul_const]
  exact norm_integral_le_of_norm_le
    ((h.envelope_integrable.const_mul (seminormFactor D M)).mul_const _)
    (h.coeff_bound.mono fun y hy ↦ by rw [← dist_eq_norm]; exact hy.2 s t)

theorem seminorm_nonneg (h : RowBound σ Y p M) :
    0 ≤ seminormFactor D M * (Y ^ (p - 2) / (2 - p)) := by
  have hh : 0 ≤ D.H := by linarith [D.hH]
  have hy : 0 ≤ Y := by linarith [h.start]
  have hp := sub_pos.mpr h.growth
  have hm := h.nonneg
  unfold seminormFactor
  positivity

/-- The normalized imaginary background, in the same profile space as the real S wave. -/
def profile (h : RowBound σ Y p M) : D.Data :=
  ofBounds D.μ _ h.seminorm_nonneg h.integrated.1 h.integrated.2

theorem profile_value (h : RowBound σ Y p M) (s : Band D.H) :
    value h.profile s = ∫ y in Ioi Y, row D σ y s := rfl

theorem profile_norm (h : RowBound σ Y p M) :
    ‖h.profile‖ ≤ M * D.H ^ 2 / Real.pi * (5 / 3 + D.H / 4) *
      (Y ^ (p - 2) / (2 - p)) := by
  have hy : 0 ≤ Y := by linarith [h.start]
  have hp := sub_pos.mpr h.growth
  have hm := h.nonneg
  have hc : 0 ≤ supFactor D M * (Y ^ (p - 2) / (2 - p)) := by
    unfold supFactor
    positivity
  exact (norm_ofBounds_le _ _ hc h.seminorm_nonneg h.integrated.1
    h.integrated.2).trans_eq (by unfold supFactor seminormFactor; ring)

theorem profile_zero (h : RowBound σ Y p M) :
    value h.profile ⟨4, le_rfl, D.hH⟩ = 0 := by
  rw [profile_value]
  simp [row, factor]

theorem profile_formula (h : RowBound σ Y p M) (s : Band D.H) :
    phaseSq s.val * value h.profile s =
      Real.sqrt ((s.val - 4) / s.val) / Real.pi *
        ∫ y in Ioi Y, value (σ y) s * J₂ (s.val - 4) y := by
  rw [profile_value, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change phaseSq s.val * row D σ y s = _
  rw [row, factor, Window.speed_of_ge s.property.1]
  let v := Real.sqrt ((s.val - 4) / s.val)
  have hw : phaseSq s.val = v ^ 2 := weight_apply D.μ s
  calc
    _ = value (σ y) s / Real.pi *
        (v ^ 2 * (s.val * v * (s.val - 4) / y ^ 3 * moment (s.val - 4) y)) := by
      rw [hw]
      unfold v
      ring
    _ = _ := by
      dsimp only [v]
      rw [normalized_identity s.property.1 y]
      ring

theorem profile_sub {τ : ℝ → D.Data} {N L : ℝ}
    (hσ : RowBound σ Y p M) (hτ : RowBound τ Y p N) (h : RowBound (σ - τ) Y p L) :
    hσ.profile - hτ.profile = h.profile := by
  apply PaperLib.LipschitzSum.ext
  intro x
  let s := x.val
  change value hσ.profile s - value hτ.profile s = value h.profile s
  rw [profile_value, profile_value, profile_value,
    ← integral_sub (hσ.row_integrable s) (hτ.row_integrable s)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [row, Pi.sub_apply, value, PaperLib.LipschitzSum.sub_apply, sub_mul, sub_div]

end RowBound
end Froissart.Scalar.Subtraction

/-!
## The integrated transfer row is the actual imaginary S wave

The pointwise projection uses only measurability and the growth envelope on the
given row. The Hölder estimate for the entire band is invoked separately.
-/

namespace Froissart.Scalar.Subtraction

open BoundedHolder Filter MeasureTheory Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {a y Y p M s : ℝ}

theorem kernel_bound (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc (-a) 0) :
    ‖kernel y t‖ ≤ a ^ 2 / y ^ 3 := by
  have ht' : 0 < y - t := by linarith [ht.2]
  have hsq : t ^ 2 ≤ a ^ 2 := by nlinarith [ht.1,ht.2]
  unfold kernel
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 2 / (y ^ 2 * (y - t)))]
  refine (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ y ^ 2 * (y - t))).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) ht.2])

theorem average (ha : 0 ≤ a) (hY : 0 < Y) (hp : p < 2)
    {σ : ℝ → ℝ} (hm : AEStronglyMeasurable σ (volume.restrict (Ioi Y)))
    (hb : ∀ y, Y < y → ‖σ y‖ ≤ M * y ^ p) :
    (∫ t in -a..0, ∫ y in Ioi Y, σ y * (kernel y t + kernel y (-a - t))) =
      2 * a * ∫ y in Ioi Y, σ y * J₂ a y := by
  let F := fun t y ↦ σ y * (kernel y t + kernel y (-a - t))
  have hk : Measurable (fun z : ℝ × ℝ ↦ kernel z.2 z.1 + kernel z.2 (-a - z.1)) := by
    unfold kernel
    fun_prop
  have hg : Integrable (fun y : ℝ ↦ y ^ (p - 3)) (volume.restrict (Ioi Y)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hY
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (-a) 0)).prod (volume.restrict (Ioi Y))) := by
    have hmem : ∀ᵐ z ∂(volume.restrict (Ioc (-a) 0)).prod (volume.restrict (Ioi Y)),
        z ∈ Ioc (-a) 0 ×ˢ Ioi Y := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)
    refine ((hg.const_mul (M * (2 * a ^ 2))).comp_snd _).mono'
      (hm.comp_snd.mul hk.aestronglyMeasurable) (hmem.mono fun z hz ↦ ?_)
    have hzy : Y < z.2 := hz.2
    have hy := hY.trans hzy
    have ht : z.1 ∈ Icc (-a) 0 := ⟨hz.1.1.le,hz.1.2⟩
    have hu : -a - z.1 ∈ Icc (-a) 0 := by constructor <;> linarith [ht.1, ht.2]
    dsimp only [Function.uncurry, F]
    rw [norm_mul, Real.rpow_sub hy, show z.2 ^ (3 : ℝ) = z.2 ^ (3 : ℕ) by norm_cast]
    exact (mul_le_mul (hb z.2 hzy) ((norm_add_le _ _).trans
      (add_le_add (kernel_bound hy ht) (kernel_bound hy hu))) (norm_nonneg _)
      ((norm_nonneg _).trans (hb z.2 hzy))).trans_eq (by ring)
  rw [intervalIntegral.integral_of_le (neg_nonpos.mpr ha),
    integral_integral_swap (f := F) hi, ← integral_const_mul (2 * a)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  dsimp only [F]
  rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr ha),
    intervalIntegral.integral_const_mul, paired_integral ha (hY.trans hy)]
  ring

private theorem phase_ratio (hs : 4 ≤ s) :
    (s - 4) / Real.sqrt (s * (s - 4)) = Real.sqrt ((s - 4) / s) := by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  have hs₀ : 0 < s := by linarith
  have ha : 0 < s - 4 := sub_pos.mpr hs
  rw [Real.sqrt_mul hs₀.le, Real.sqrt_div ha.le]
  have hs' := Real.sqrt_pos.mpr hs₀
  have ha' := Real.sqrt_pos.mpr ha
  field_simp
  nlinarith [Real.sq_sqrt ha.le]

/-- A fixed energy only needs an envelope at that energy. No uniformity or
regularity in s is assumed for the density in this theorem. -/
theorem im_of_row {A : Point → ℂ} {B : Bank → Point → ℂ} (hA : HasBankValues A B)
    (hs : 4 ≤ s) (hY : 0 < Y) (hp : p < 2)
    {σ : ℝ → ℝ} (hm : AEStronglyMeasurable σ (volume.restrict (Ioi Y)))
    (hb : ∀ y, Y < y → ‖σ y‖ ≤ M * y ^ p)
    (hrow : ∀ t ∈ Icc (4 - s) 0, (upperTrace B s t).im =
      Real.pi⁻¹ * ∫ y in Ioi Y, σ y * (kernel y t + kernel y (4 - s - t))) :
    (partialWave B 0 s).im = Real.sqrt ((s - 4) / s) / Real.pi *
      ∫ y in Ioi Y, σ y * J₂ (s - 4) y := by
  have h₁ : (∫ t in (4 - s)..0, upperTrace B s t).im =
      ∫ t in (4 - s)..0, (upperTrace B s t).im :=
    (intervalIntegral.intervalIntegral_im ((continuous_upperTrace hA hs).intervalIntegrable _ _)).symm
  have h₂ : (∫ t in (4 - s)..0, (upperTrace B s t).im) =
      ∫ t in (4 - s)..0, Real.pi⁻¹ *
        ∫ y in Ioi Y, σ y * (kernel y t + kernel y (4 - s - t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ hrow t ?_
    rwa [uIcc_of_le (sub_nonpos.mpr hs)] at ht
  have h₃ := average (sub_nonneg.mpr hs) hY hp hm hb
  rw [neg_sub] at h₃
  simp only [partialWave, legendre_zero, Complex.ofReal_one, mul_one, Complex.div_ofReal_im]
  rw [h₁, h₂, intervalIntegral.integral_const_mul, h₃, ← phase_ratio hs]
  ring

namespace RowBound

variable {D : Window} {σ : ℝ → D.Data}

/-- The actual double-spectral S wave, including threshold. -/
theorem im_profile (h : RowBound σ Y p M)
    {A : Point → ℂ} {B : Bank → Point → ℂ} (hA : HasBankValues A B) (x : Band D.H)
    (hrow : ∀ t ∈ Icc (4 - x.val) 0, (upperTrace B x t).im =
      Real.pi⁻¹ * ∫ y in Ioi Y, value (σ y) x * (kernel y t + kernel y (4 - x.val - t))) :
    (partialWave B 0 x).im = phaseSq x.val * value h.profile x := by
  rw [h.profile_formula]
  exact im_of_row hA x.property.1 (zero_lt_one.trans_le h.start) h.growth
    (h.measurable x) (M := M) (fun y hy ↦ (norm_value_le _ _).trans (h.bound y hy)) hrow

end RowBound
end Froissart.Scalar.Subtraction
