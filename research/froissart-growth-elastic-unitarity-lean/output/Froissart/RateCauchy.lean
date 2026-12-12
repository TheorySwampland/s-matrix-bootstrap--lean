module

public import Froissart.RateInterpolation
public import Froissart.CauchyJump
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The same filtered row as a light Cauchy transform and a finite heavy polynomial

The geometric remainder need only be evaluated away from the light cut.
To specify the two banks, keep the Cauchy transform on its own and use the
polynomial on the heavy-root charts. Its light jump vanishes exactly.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy
open scoped Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

variable {x t θ μ M : ℝ} {w z : ℂ} {σ : ℝ → ℝ}

/-- Coefficient of the power with exponent k + 1, before integrating in x. -/
def coefficient (k : ℕ) (x : ℝ) : ℝ :=
  2 / d / ((r x)⁻¹ - r x) * ((r x)⁻¹ ^ (k+1) - r x ^ (k+1))

def counter (n : ℕ) (x : ℝ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, (coefficient k x : ℂ) * w ^ (k+1)

/-- The degree-indexed moment is real even on the complex charts. -/
def moment (σ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (4 : ℝ)..18, σ x * coefficient k x

def modes (σ : ℝ → ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, (moment σ k : ℂ) * w ^ (k+1)

def modeMix (σ : ℝ → ℝ) (n : ℕ) (θ : ℝ) (w : ℂ) : ℂ :=
  ((1-θ : ℝ) : ℂ) * modes σ n w + (θ : ℂ) * modes σ (n+1) w

def light (σ : ℝ → ℝ) : ℝ → ℂ :=
  (Icc (4 : ℝ) 18).indicator (fun x => (σ x : ℂ))

def regularRow (σ : ℝ → ℝ) (n : ℕ) (θ : ℝ) (z : ℂ) : ℂ :=
  ((1 / π : ℝ) : ℂ) * (transform (light σ) z - modeMix σ n θ (conformal false z))

def chartRow (σ : ℝ → ℝ) (n : ℕ) (θ : ℝ) (e : Bool) (z : ℂ) : ℂ :=
  ((1 / π : ℝ) : ℂ) * (bank (light σ) e z - modeMix σ n θ (conformal e z))

theorem SmallRoot.ne_zero (hw : SmallRoot z w) : w ≠ 0 := by
  intro h
  have he := hw.eq
  rw [h] at he
  norm_num [d] at he

theorem conformal_off (hz : ¬ OnCut z) : SmallRoot z (conformal false z) := by
  rw [← conformal_block.agree (chartSign false z) z hz]
  exact conformal_root (onSide_chartSign false z)

/-- Beyond 20 the small root has the negative real sign on both banks. -/
theorem conformal_far (e : Bool) (ht : c+d < t) :
    conformal e t = -(r (2*c-t) : ℂ) := by
  have ht' : 2*c-t < c-d := by linarith
  refine (conformal_root (real_side e t)).unique ?_ ?_
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (r_pos _).le]
    exact r_lt_one ht'
  · have h := congrArg Complex.ofReal (r_equation ht'.le)
    push_cast at h
    linear_combination h

theorem SmallRoot.factor (hw : SmallRoot z w) (hx : x ∈ Icc (4 : ℝ) 18) :
    (1 - w / (r x : ℂ)) * (1 - w * (r x : ℂ)) =
      ((x : ℂ) - z) * (2 / (d : ℂ) * w) := by
  have h := congrArg Complex.ofReal (r_equation (light_support hx).2.le)
  push_cast at h
  have hu : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (r_pos _).ne'
  have hd : (d : ℂ) ≠ 0 := by norm_num [d]
  rw [one_sub_div hu, div_mul_eq_mul_div]
  field_simp
  linear_combination (r x : ℂ) * hw.eq - w * h

theorem light_ne (hz : ¬ OnCut z) (hx : x ∈ Icc (4 : ℝ) 18) : (x : ℂ) - z ≠ 0 := by
  intro he
  have h := sub_eq_zero.mp he
  rw [← h] at hz
  exact hz ⟨rfl, hx.1⟩

/-- The formula for the geometric kernel also holds on the heavy banks. -/
def OutsideLight (z : ℂ) : Prop := ∀ x ∈ Icc (4 : ℝ) 18, (x : ℂ) - z ≠ 0

theorem outsideLight_of_far (ht : 18 < t) : OutsideLight (t : ℂ) := by
  intro x hx he
  exact (hx.2.trans_lt ht).ne (Complex.ofReal_injective (sub_eq_zero.mp he))

theorem SmallRoot.denominators (hw : SmallRoot z w) (hz : OutsideLight z)
    (hx : x ∈ Icc (4 : ℝ) 18) :
    1 - w / (r x : ℂ) ≠ 0 ∧ 1 - w * (r x : ℂ) ≠ 0 := by
  apply mul_ne_zero_iff.mp
  rw [hw.factor hx]
  exact mul_ne_zero (hz x hx)
    (mul_ne_zero (div_ne_zero (by norm_num) (by norm_num [d])) hw.ne_zero)

theorem reciprocal_gap (hx : x ∈ Icc (4 : ℝ) 18) : (r x)⁻¹ - r x ≠ 0 := by
  have h := r_lt_one (light_support hx).2
  exact (sub_pos.mpr (h.trans ((one_lt_inv₀ (r_pos x)).mpr h))).ne'

/-- Before any subtraction the kernel is exactly the raw Cauchy pole. -/
theorem complexTail_zero (hw : SmallRoot z w) (hz : OutsideLight z)
    (hx : x ∈ Icc (4 : ℝ) 18) : complexTail 0 x w = kernel z x := by
  obtain ⟨ha,hb⟩ := hw.denominators hz hx
  have hgap : (r x : ℂ)⁻¹ - (r x : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_inv] using
      Complex.ofReal_ne_zero.mpr (reciprocal_gap hx)
  have hn : 2 / (d : ℂ) * w ≠ 0 :=
    mul_ne_zero (div_ne_zero (by norm_num) (by norm_num [d])) hw.ne_zero
  have he : w / (r x : ℂ) * (1 - w * (r x : ℂ)) -
      (1 - w / (r x : ℂ)) * (w * (r x : ℂ)) =
      ((r x : ℂ)⁻¹ - (r x : ℂ)) * w := by
    rw [div_eq_mul_inv]
    ring
  simp only [complexTail, Nat.zero_add, pow_one, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [kernel, div_sub_div _ _ ha hb, he, ← mul_div_assoc, ← mul_assoc,
    div_mul_cancel₀ _ hgap, hw.factor hx, div_eq_mul_inv (2 / (d : ℂ) * w), mul_inv,
    mul_left_comm, mul_inv_cancel₀ hn, mul_one]

theorem complexTail_step (hw : SmallRoot z w) (hz : OutsideLight z)
    (hx : x ∈ Icc (4 : ℝ) 18) (n : ℕ) :
    complexTail n x w - complexTail (n+1) x w =
      (coefficient n x : ℂ) * w ^ (n+1) := by
  obtain ⟨ha,hb⟩ := hw.denominators hz hx
  have hp (q : ℂ) (hq : 1-q ≠ 0) :
      q ^ (n+1) / (1-q) - q ^ (n+1+1) / (1-q) = q ^ (n+1) := by
    rw [← sub_div, div_eq_iff hq, pow_succ q (n+1)]
    ring
  rw [complexTail, complexTail, ← mul_sub, sub_sub_sub_comm, hp _ ha, hp _ hb,
    coefficient, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_inv, div_eq_mul_inv w, mul_pow, mul_pow]
  ring

theorem complexTail_eq (hw : SmallRoot z w) (hz : OutsideLight z)
    (hx : x ∈ Icc (4 : ℝ) 18) (n : ℕ) :
    complexTail n x w = kernel z x - counter n x w := by
  induction n with
  | zero => simp [complexTail_zero hw hz hx, counter]
  | succ n ih =>
    have h := complexTail_step hw hz hx n
    rw [ih] at h
    rw [counter, Finset.sum_range_succ]
    rw [counter] at h
    linear_combination -h

theorem continuousOn_coefficient (k : ℕ) : ContinuousOn (coefficient k) (Icc 4 18) := by
  have hr : ContinuousOn r (Icc 4 18) := r_continuousOn.mono fun _ hx => (light_support hx).2
  have hi := hr.inv₀ fun x _ => (r_pos x).ne'
  exact (continuousOn_const.div (hi.sub hr) (fun _ hx => reciprocal_gap hx)).mul
    ((hi.pow _).sub (hr.pow _))

theorem continuousOn_counter (n : ℕ) (w : ℂ) :
    ContinuousOn (fun x => counter n x w) (Icc 4 18) := by
  unfold counter
  exact continuousOn_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_coefficient k)).mul continuousOn_const

theorem continuousOn_kernel (hz : OutsideLight z) : ContinuousOn (kernel z) (Icc 4 18) :=
  (Complex.continuous_ofReal.continuousOn.sub continuousOn_const).inv₀
    (fun x hx => hz x hx)

theorem continuousOn_complexTail_off (hw : SmallRoot z w) (hz : OutsideLight z) (n : ℕ) :
    ContinuousOn (fun x => complexTail n x w) (Icc 4 18) := by
  apply ContinuousOn.congr ((continuousOn_kernel hz).sub (continuousOn_counter n w))
  exact fun _ hx => complexTail_eq hw hz hx n

theorem transform_light (σ : ℝ → ℝ) (z : ℂ) :
    transform (light σ) z = ∫ x in (4 : ℝ)..18, (σ x : ℂ) * kernel z x := by
  have he : (fun x => kernel z x • light σ x) =
      (Icc (4 : ℝ) 18).indicator (fun x => (σ x : ℂ) * kernel z x) := by
    funext x
    by_cases hx : x ∈ Icc (4 : ℝ) 18 <;> simp [light, hx, smul_eq_mul, mul_comm]
  rw [transform, he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (4 : ℝ) ≤ 18)]

theorem integral_counter (hσ : ContinuousOn σ (Icc 4 18)) (n : ℕ) (w : ℂ) :
    (∫ x in (4 : ℝ)..18, (σ x : ℂ) * counter n x w) = modes σ n w := by
  have hi (k : ℕ) : IntervalIntegrable
      (fun x => (σ x : ℂ) * ((coefficient k x : ℂ) * w ^ (k+1))) volume 4 18 :=
    ((Complex.continuous_ofReal.comp_continuousOn hσ).mul
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_coefficient k)).mul
        continuousOn_const)).intervalIntegrable_of_Icc (by norm_num)
  simp only [counter, Finset.mul_sum, modes]
  rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [moment, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
  simp only [Complex.ofReal_mul, mul_assoc]

theorem integral_complexTail (hσ : ContinuousOn σ (Icc 4 18)) (hw : SmallRoot z w)
    (hz : OutsideLight z) (n : ℕ) :
    (∫ x in (4 : ℝ)..18, (σ x : ℂ) * complexTail n x w) =
      transform (light σ) z - modes σ n w := by
  have h := Complex.continuous_ofReal.comp_continuousOn hσ
  have h₀ : IntervalIntegrable (fun x => (σ x : ℂ) * kernel z x) volume 4 18 :=
    (h.mul (continuousOn_kernel hz)).intervalIntegrable_of_Icc (by norm_num)
  have h₁ : IntervalIntegrable (fun x => (σ x : ℂ) * counter n x w) volume 4 18 :=
    (h.mul (continuousOn_counter n w)).intervalIntegrable_of_Icc (by norm_num)
  rw [transform_light, ← integral_counter hσ, ← intervalIntegral.integral_sub h₀ h₁]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num : (4 : ℝ) ≤ 18)] at hx
  rw [complexTail_eq hw hz hx n, mul_sub]

/-- The global Cauchy representation and the rapidly decaying kernel define
one transfer row whenever the light pole is off the integration interval. -/
theorem complexRow_formula (hσ : ContinuousOn σ (Icc 4 18)) (hw : SmallRoot z w)
    (hz : OutsideLight z) (n : ℕ) (θ : ℝ) :
    ((1 / π : ℝ) : ℂ) * (transform (light σ) z - modeMix σ n θ w) =
      complexRow σ n θ w := by
  have h := Complex.continuous_ofReal.comp_continuousOn hσ
  have hi (k : ℕ) (a : ℂ) : IntervalIntegrable
      (fun x => a * ((σ x : ℂ) * complexTail k x w)) volume 4 18 :=
    (continuousOn_const.mul (h.mul (continuousOn_complexTail_off hw hz k))).intervalIntegrable_of_Icc
      (by norm_num)
  have he (x : ℝ) : (σ x : ℂ) * complexMix n θ x w =
      ((1-θ : ℝ) : ℂ) * ((σ x : ℂ) * complexTail n x w) +
      (θ : ℂ) * ((σ x : ℂ) * complexTail (n+1) x w) := by
    unfold complexMix
    ring
  change ((1 / π : ℝ) : ℂ) * (transform (light σ) z - modeMix σ n θ w) =
    ((1 / π : ℝ) : ℂ) * ∫ x in (4 : ℝ)..18, (σ x : ℂ) * complexMix n θ x w
  simp_rw [he]
  rw [intervalIntegral.integral_add (hi n _) (hi (n+1) _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_complexTail hσ hw hz,
    integral_complexTail hσ hw hz, modeMix, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem regularRow_eq (hσ : ContinuousOn σ (Icc 4 18)) (hz : ¬ OnCut z) (n : ℕ) (θ : ℝ) :
    regularRow σ n θ z = complexRow σ n θ (conformal false z) :=
  complexRow_formula hσ (conformal_off hz) (fun _ hx => light_ne hz hx) n θ

theorem light_support_le (σ : ℝ → ℝ) : tsupport (light σ) ⊆ Icc (4 : ℝ) 18 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  exact hx (by simp [light, h])

theorem light_compact (σ : ℝ → ℝ) : HasCompactSupport (light σ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (light_support_le σ))

theorem light_off (σ : ℝ → ℝ) (hz : ¬ OnCut z) :
    z ∉ ((↑) : ℝ → ℂ) '' tsupport (light σ) :=
  not_mem_of_offCut ((light_support_le σ).trans Icc_subset_Ici_self) hz

theorem integrable_light (hσ : ContinuousOn σ (Icc 4 18)) : Integrable (light σ) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((Complex.continuous_ofReal.comp_continuousOn hσ).integrableOn_compact isCompact_Icc)

theorem chartRow_eq (hσ : ContinuousOn σ (Icc 4 18)) (hz : OutsideLight z)
    {e : Bool} (he : OnSide e z) (n : ℕ) (θ : ℝ) :
    chartRow σ n θ e z = complexRow σ n θ (conformal e z) := by
  have ho : z ∉ ((↑) : ℝ → ℂ) '' tsupport (light σ) := by
    rintro ⟨x,hx,rfl⟩
    exact hz x (light_support_le _ hx) (sub_self _)
  rw [chartRow, bank_off (integrable_light hσ) (light_compact σ) _ ho]
  exact complexRow_formula hσ (conformal_root he) hz n θ

theorem chartRow_far (hσ : ContinuousOn σ (Icc 4 18)) (ht : 18 < t) (n : ℕ) (θ : ℝ) (e : Bool) :
    chartRow σ n θ e t = complexRow σ n θ (conformal e t) :=
  chartRow_eq hσ (outsideLight_of_far ht) (real_side e t) n θ

theorem chartRow_agree (hσ : Integrable (light σ)) (hz : ¬ OnCut z)
    (n : ℕ) (θ : ℝ) (e : Bool) : chartRow σ n θ e z = regularRow σ n θ z := by
  rw [chartRow, regularRow, bank_off hσ (light_compact σ) _ (light_off σ hz),
    conformal_block.agree e z hz]

theorem chartRow_gap (hσ : Regular (light σ) μ M) (ht : 20 < t)
    (n : ℕ) (θ : ℝ) : chartRow σ n θ true t = chartRow σ n θ false t := by
  have he : light σ t = 0 := by
    have h : t ∉ Icc (4 : ℝ) 18 := fun ht' => by linarith [ht'.2]
    simp [light, h]
  have h := hσ.bank_jump t
  rw [he, smul_zero] at h
  have ht' : c+d < t := by unfold c d; linarith
  rw [chartRow, chartRow, sub_eq_zero.mp h, conformal_far true ht', conformal_far false ht']

theorem chartRow_jump (hσ : Regular (light σ) μ M) (ht : t ∈ Icc (4 : ℝ) 18)
    (n : ℕ) (θ : ℝ) :
    chartRow σ n θ true t - chartRow σ n θ false t = 2 * Complex.I * (σ t : ℂ) := by
  have h := (light_support ht).2
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [chartRow, chartRow, conformal_real true h, conformal_real false h, ← mul_sub,
    sub_sub_sub_cancel_right, hσ.bank_jump, smul_eq_mul, light, indicator_of_mem ht,
    Complex.ofReal_div, Complex.ofReal_one]
  field_simp

theorem regularRow_physical (hσ : ContinuousOn σ (Icc 4 18)) (ht : t ≤ 0) (n : ℕ) (θ : ℝ) :
    regularRow σ n θ t = (row σ n θ t : ℂ) := by
  have hz : ¬ OnCut (t : ℂ) := by simp [OnCut]; linarith
  have ht' : t < c-d := by unfold c d; linarith
  rw [regularRow_eq hσ hz, complexRow_physical _ _ _ _ ht']

theorem regularRow_hermitian (σ : ℝ → ℝ) (hz : ¬ OnCut z) (n : ℕ) (θ : ℝ) :
    regularRow σ n θ (star z) = star (regularRow σ n θ z) := by
  have hreal (x : ℝ) : star (light σ x) = light σ x := by
    by_cases hx : x ∈ Icc (4 : ℝ) 18 <;> simp [light, hx]
  rw [regularRow, regularRow, transform_star hreal, conformal_block.hermitian z hz]
  simp only [modeMix, modes, star_sum, star_sub, star_add, star_mul, star_pow]
  simp [mul_comm]

theorem regularRow_holomorphic (hσ : Integrable (light σ)) (n : ℕ) (θ : ℝ) :
    DifferentiableOn ℂ (regularRow σ n θ) {z | ¬ OnCut z} := by
  have ht : DifferentiableOn ℂ (transform (light σ)) {z | ¬ OnCut z} :=
    fun z hz => (differentiableAt_transform hσ (light_off σ hz)
      (light_compact σ)).differentiableWithinAt
  have hw : Differentiable ℂ (modeMix σ n θ) := by unfold modeMix modes; fun_prop
  exact (ht.sub (hw.comp_differentiableOn conformal_block.holomorphic)).const_mul _

/-- The single row family used for the energy reconstruction. -/
def filtered (ρ : ℝ → ℝ → ℝ) (y : ℝ) : ℂ → ℂ :=
  regularRow (ρ y) (degree y) (fraction y)

def filteredChart (ρ : ℝ → ℝ → ℝ) (y : ℝ) : Bool → ℂ → ℂ :=
  chartRow (ρ y) (degree y) (fraction y)

variable {ρ : ℝ → ℝ → ℝ} {y : ℝ}

theorem filtered_eq_profile (hρ : ContinuousOn (ρ y) (Icc 4 18)) (hz : ¬ OnCut z) :
    filtered ρ y z = profile ρ (conformal false z) y :=
  regularRow_eq hρ hz _ _

theorem filteredChart_far (hρ : ContinuousOn (ρ y) (Icc 4 18)) (ht : 18 < t) (e : Bool) :
    filteredChart ρ y e t = profile ρ (conformal e t) y :=
  chartRow_far hρ ht _ _ _

theorem filteredChart_zero (hρ : Regular (light (ρ y)) μ M)
    (h : ∀ x ∈ Icc (4 : ℝ) 18, ρ y x = 0) (e : Bool) (z : ℂ) :
    filteredChart ρ y e z = 0 := by
  have hl : light (ρ y) = 0 := by
    funext x
    by_cases hx : x ∈ Icc (4 : ℝ) 18
    · simp [light, hx, h x hx]
    · simp [light, hx]
  have hb : bank (light (ρ y)) e z = 0 := by
    have h' := hρ.bank_smul 0 e z
    rw [zero_smul, zero_smul] at h'
    rw [hl]
    exact h'
  have hm (k : ℕ) : moment (ρ y) k = 0 := by
    have he : (∫ x in (4 : ℝ)..18, ρ y x * coefficient k x) = ∫ _ in (4 : ℝ)..18, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num : (4 : ℝ) ≤ 18)] at hx
      rw [h x hx, zero_mul]
    rw [moment, he, intervalIntegral.integral_zero]
  simp [filteredChart, chartRow, hb, modeMix, modes, hm]

end Froissart.Rate
