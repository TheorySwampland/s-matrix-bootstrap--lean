module

public import Froissart.Wave
public import Froissart.CauchyJump
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The optical coefficient of the delayed forward summand

At the forward point the subtracted logarithm is L(1). With the argument
approaching the negative real axis from below the imaginary part is −π.
We first compute the exact coefficient from the main term and an o(1)
remainder in the logarithmic profile. The original smearing is in a separate module.

The last section computes the removable zero-transfer value and the
intercept derivative of its average. A complete analytic seed and bounds
for the other two transfer terms are separate inputs.
-/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedForward

/-- H₀ = h₀ − iπ on the upper physical bank. -/
def phase (h : ℝ) : ℂ := (h : ℂ) - π * Complex.I

/-- Zero-transfer summand after the intercept differentiation.
Here d = γ'(0), m is the mean of the λ distribution, and β(0) = 1. -/
def principal (d m : ℝ) (H : ℂ) : ℂ :=
  -((d : ℂ) * m) * Complex.exp (H / 2) * (H ^ 2 + (π : ℂ) ^ 2)

def coefficient (d m L : ℝ) : ℝ := 32 * π * d * m * Real.exp (-L / 2)

variable {d m L s : ℝ}

theorem coefficient_pos (hd : 0 < d) (hm : 0 < m) (L : ℝ) : 0 < coefficient d m L := by
  unfold coefficient
  positivity

theorem beta_zero {T : ℝ} (hT : 0 < T) (M : ℕ) :
    (2 * √T / (√T + √(T - 0))) ^ (2 * M) = 1 := by
  rw [sub_zero, ← two_mul, div_self (by positivity), one_pow]

theorem exp_phase (h : ℝ) :
    Complex.exp (phase h / 2) = (Real.exp (h / 2) : ℂ) * (-Complex.I) := by
  rw [show phase h / 2 = ((h / 2 : ℝ) : ℂ) + (-(π : ℂ) / 2 * Complex.I) by
        unfold phase; push_cast; ring,
    Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, Complex.ofReal_exp]

/-- The π² in F₀ cancels the real part of (−iπ)² exactly. -/
theorem principal_im (d m h : ℝ) :
    (principal d m (phase h)).im = d * m * Real.exp (h / 2) * h ^ 2 := by
  rw [principal, exp_phase]
  simp only [phase, sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem continuous_principal (d m : ℝ) : Continuous (principal d m) := by
  unfold principal
  fun_prop

/-- The kinematic normalization tends to one from the physical side. -/
theorem kinematic_limit :
    Tendsto (fun s : ℝ ↦ √(s * (s - 4)) / s) atTop (𝓝 1) := by
  have he : Tendsto (fun s : ℝ ↦ 1 - 4 / s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.const_div_atTop (4 : ℝ))
  have hh := he.sqrt
  rw [Real.sqrt_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [show 1 - 4 / s = s * (s - 4) / s ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]

variable {u : ℝ → ℝ}

/-- Only an additive o(1) error in the logarithm is needed. -/
theorem principal_limit (hu : Tendsto (fun s ↦ u s - 2 * log s) atTop (𝓝 (-L))) (d m : ℝ) :
    Tendsto (fun s ↦ (principal d m (phase (u s))).im / s / (log s) ^ 2)
      atTop (𝓝 (4 * d * m * Real.exp (-L / 2))) := by
  have he : Tendsto (fun s ↦ Real.exp (u s / 2) / s) atTop (𝓝 (Real.exp (-L / 2))) := by
    refine (hu.div_const 2).rexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [show (u s - 2 * log s) / 2 = u s / 2 - log s by ring, Real.exp_sub, Real.exp_log hs]
  have hr : Tendsto (fun s ↦ u s / log s) atTop (𝓝 2) := by
    have ht := (hu.div_atTop Real.tendsto_log_atTop).add_const 2
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hl := Real.log_pos hs
    field_simp
    <;> ring
  rw [show 4 * d * m * Real.exp (-L / 2) = d * m * Real.exp (-L / 2) * (2 : ℝ) ^ 2 by ring]
  refine ((he.const_mul (d * m)).mul (hr.pow 2)).congr' (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [principal_im, div_pow]
  ring

/-- An O(s) error in the forward trace is harmless. In particular either
crossed summand may be merely bounded. -/
theorem optical_limit {B : Bank → Point → ℂ}
    (hu : Tendsto (fun s ↦ u s - 2 * log s) atTop (𝓝 (-L)))
    (hb : ∀ᶠ s : ℝ in atTop, ‖upperTrace B s 0 - principal d m (phase (u s))‖ ≤ s) :
    Tendsto (fun s ↦ crossSection B s / (log s) ^ 2) atTop (𝓝 (coefficient d m L)) := by
  have hl : Tendsto (fun s : ℝ ↦ (log s) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop
  have herr : Tendsto (fun s ↦ ((upperTrace B s 0).im -
      (principal d m (phase (u s))).im) / s / (log s) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hl.const_div_atTop 1)
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with s h hs
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg _), norm_div, Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs, ← Complex.sub_im]
    exact div_le_div_of_nonneg_right
      ((div_le_one hs).mpr ((Complex.abs_im_le_norm _).trans h)) (sq_nonneg _)
  have ht := (herr.add (principal_limit hu d m)).const_mul (8 * π)
  have hall := ht.div kinematic_limit one_ne_zero
  rw [zero_add, div_one, show 8 * π * (4 * d * m * Real.exp (-L / 2)) =
    coefficient d m L by unfold coefficient; ring] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_gt_atTop (4 : ℝ)] with s hs
  have hs₀ : 0 < s := by linarith
  have hden : 0 < √(s * (s - 4)) := Real.sqrt_pos.mpr (mul_pos hs₀ (sub_pos.mpr hs))
  have hlog : 0 < log s := Real.log_pos (by linarith)
  simp only [Pi.div_apply,crossSection]
  field_simp
  <;> ring
/-! ## The two scalar factors in the coefficient -/

/-- Complex trajectory of the delayed seed, with a = √T. -/
def trajectory (g a : ℝ) (z : ℂ) : ℂ :=
  (g : ℂ) * (((√a : ℂ) - Complex.sqrt (a - z)) / ((√a : ℂ) + Complex.sqrt (a - z)))

open scoped ComplexOrder in
theorem trajectory_deriv (g : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (trajectory g a) ((g / (4 * a) : ℝ) : ℂ) 0 := by
  let x : ℂ := (√a : ℂ)
  let w := fun z : ℂ ↦ Complex.sqrt (a - z)
  have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have hx₂ : x ^ 2 = a := by
    unfold x
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
  have hw₀ : w 0 = x := by
    unfold w x
    rw [sub_zero, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ha.le), Complex.ofReal_re]
  have hcut : (a : ℂ) - 0 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ha))
  have hw : DifferentiableAt ℂ w 0 :=
    (Complex.differentiableAt_sqrt hcut).comp 0
      ((hasDerivAt_id' (0 : ℂ)).const_sub (a : ℂ)).differentiableAt
  have hsq : w ^ 2 = fun z : ℂ ↦ (a : ℂ) - z := by
    funext z
    change Complex.sqrt ((a : ℂ) - z) ^ 2 = (a : ℂ) - z
    exact Complex.cpow_ofNat_inv_pow _ 2
  have h₂ := hw.hasDerivAt.pow 2
  rw [hsq] at h₂
  have hder : 2 * x * deriv w 0 = -1 := by
    simpa [hw₀] using h₂.unique ((hasDerivAt_id' (0 : ℂ)).const_sub (a : ℂ))
  have hn : x + w 0 ≠ 0 := by
    rw [hw₀, ← two_mul]
    exact mul_ne_zero two_ne_zero hx
  have hd : HasDerivAt (trajectory g a)
      ((g : ℂ) * ((-deriv w 0 * (x + w 0) - (x - w 0) * deriv w 0) / (x + w 0) ^ 2)) 0 :=
    ((hw.hasDerivAt.const_sub x).div (hw.hasDerivAt.const_add x) hn).const_mul (g : ℂ)
  have hnum : -deriv w 0 * (x + x) - (x - x) * deriv w 0 = 1 := by
    linear_combination -hder
  have hden : (x + x) ^ 2 = 4 * (a : ℂ) := by rw [← hx₂]; ring
  rw [hw₀, hnum, hden, ← mul_div_assoc, mul_one] at hd
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact hd

theorem mean_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (1 : ℝ) 2) : Integrable (fun x : ℝ ↦ x) ν := by
  refine (integrable_const (2 : ℝ)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_of_nonneg (zero_le_one.trans hx.1)]
  exact hx.2

theorem mean_mem {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (1 : ℝ) 2) : (∫ x, x ∂ν) ∈ Icc (1 : ℝ) 2 := by
  have hi := mean_integrable hν
  have h₁ := integral_mono_ae (integrable_const (1 : ℝ)) hi (hν.mono fun _ hx ↦ hx.1)
  have h₂ := integral_mono_ae hi (integrable_const (2 : ℝ)) (hν.mono fun _ hx ↦ hx.2)
  simp only [integral_const, probReal_univ, one_smul] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-! ## The removable quotient and intercept derivative at zero transfer -/

def numerator (H v : ℂ) : ℂ := Complex.exp ((1 + v) * (H / 2))

def denominator (v : ℂ) : ℂ := Complex.cos (v * ((π : ℂ) / 2))

def sine (v : ℂ) : ℂ := Complex.sin (v * ((π : ℂ) / 2))

/-- The intercept r and the trajectory z enter Γ only through v = r + z. -/
def gammaTerm (H v : ℂ) : ℂ := -(numerator H v / denominator v)

theorem gammaTerm_eq (H r z : ℂ) :
    gammaTerm H (r + z) =
      -Complex.exp ((1 + r + z) * H / 2) / Complex.cos ((π : ℂ) * (r + z) / 2) := by
  rw [gammaTerm, numerator, denominator, neg_div,
    show (1 + (r + z)) * (H / 2) = (1 + r + z) * H / 2 by ring,
    show (r + z) * ((π : ℂ) / 2) = (π : ℂ) * (r + z) / 2 by ring]

def gammaSlope (H v : ℂ) : ℂ :=
  -((numerator H v * (H / 2) * denominator v -
    numerator H v * (-sine v * ((π : ℂ) / 2))) / denominator v ^ 2)

theorem numerator_deriv (H v : ℂ) :
    HasDerivAt (numerator H) (numerator H v * (H / 2)) v := by
  unfold numerator
  simpa only [one_mul] using!
    ((((hasDerivAt_id' v).const_add 1).mul_const (H / 2)).cexp)

theorem denominator_deriv (v : ℂ) :
    HasDerivAt denominator (-sine v * ((π : ℂ) / 2)) v := by
  unfold denominator sine
  simpa only [one_mul] using!
    ((hasDerivAt_id' v).mul_const ((π : ℂ) / 2)).ccos

theorem sine_deriv (v : ℂ) :
    HasDerivAt sine (denominator v * ((π : ℂ) / 2)) v := by
  unfold denominator sine
  simpa only [one_mul] using!
    ((hasDerivAt_id' v).mul_const ((π : ℂ) / 2)).csin

theorem gammaTerm_deriv (H v : ℂ) (hv : denominator v ≠ 0) :
    HasDerivAt (gammaTerm H) (gammaSlope H v) v :=
  ((numerator_deriv H v).div (denominator_deriv v) hv).neg

/-- The second derivative contributes the positive π² term from the secant. -/
theorem gammaSlope_deriv_zero (H : ℂ) :
    HasDerivAt (gammaSlope H)
      (-(Complex.exp (H / 2) * ((H / 2) ^ 2 + ((π : ℂ) / 2) ^ 2))) 0 := by
  have he := numerator_deriv H 0
  have hc := denominator_deriv 0
  have hs := sine_deriv 0
  have hn := ((he.mul_const (H / 2)).mul hc).sub
    (he.mul (hs.neg.mul_const ((π : ℂ) / 2)))
  have hne : (denominator ^ 2) 0 ≠ 0 := by simp [denominator]
  refine (hn.div (hc.pow 2) hne).neg.congr_deriv ?_
  simp [numerator, denominator, sine]
  <;> ring

/-- The odd divided difference in the variable w before substituting w = √v. -/
def divided (γ : ℂ → ℂ) (H r : ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  (gammaTerm H (r + a * γ w) - gammaTerm H (r + a * γ (-w))) / w

variable {γ : ℂ → ℂ} {r : ℂ}

theorem divided_limit (hγ : HasDerivAt γ (d : ℂ) 0) (h₀ : γ 0 = 0)
    (H : ℂ) (hr : denominator r ≠ 0) (a : ℝ) :
    Tendsto (divided γ H r a) (𝓝[≠] 0)
      (𝓝 ((a : ℂ) * (2 * d * gammaSlope H r))) := by
  let g := fun w : ℂ ↦ gammaTerm H (r + a * γ w)
  let q := gammaSlope H r * ((a : ℂ) * d)
  have hs : HasDerivAt (gammaTerm H) (gammaSlope H r) (r + a * γ 0) := by
    simpa only [h₀, mul_zero, add_zero] using gammaTerm_deriv H r hr
  have hg : HasDerivAt g q 0 :=
    hs.comp (h₂ := gammaTerm H) (h := fun w => r + (a : ℂ) * γ w) 0 ((hγ.const_mul (a : ℂ)).const_add r)
  have hg' : HasDerivAt g q (-0) := by simpa only [neg_zero] using hg
  have hneg : HasDerivAt (fun w : ℂ ↦ g (-w)) (q * -1) 0 :=
    hg'.comp 0 (hasDerivAt_id' (0 : ℂ)).neg
  have ht := (hg.sub hneg).tendsto_slope_zero
  rw [show q - q * -1 = (a : ℂ) * (2 * d * gammaSlope H r) by unfold q; ring] at ht
  refine ht.congr' (Eventually.of_forall fun w ↦ ?_)
  simp only [Pi.sub_apply, zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul,
    divided, g, div_eq_inv_mul]

private theorem sqrt_punctured :
    Tendsto Complex.sqrt (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  have hs (z : ℂ) : Complex.sqrt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [norm_zero] using (continuous_norm.tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    have hu := ht.sqrt
    rw [Real.sqrt_zero] at hu
    refine hu.congr' (Eventually.of_forall fun z ↦ ?_)
    have he := congrArg norm (hs z)
    rw [norm_pow] at he
    dsimp only
    rw [dist_zero_right, ← he, Real.sqrt_sq (norm_nonneg _)]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change Complex.sqrt z ≠ 0
    intro he
    exact hz (show z = 0 by simpa [he] using (hs z).symm)

/-- Define Φ(H,0;a) by the actual limit in v, not by substituting zero into a
totalized quotient. -/
def removed (γ : ℂ → ℂ) (H r : ℂ) (a : ℝ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (fun v ↦ divided γ H r a (Complex.sqrt v))

theorem removed_eq (hγ : HasDerivAt γ (d : ℂ) 0) (h₀ : γ 0 = 0)
    (H : ℂ) (hr : denominator r ≠ 0) (a : ℝ) :
    removed γ H r a = (a : ℂ) * (2 * d * gammaSlope H r) :=
  ((divided_limit hγ h₀ H hr a).comp sqrt_punctured).limUnder_eq

def average (γ : ℂ → ℂ) (ν : Measure ℝ) (H r : ℂ) : ℂ := ∫ a, removed γ H r a ∂ν

/-- The removable value is exactly linear in λ. Hence we can integrate it
before differentiating in the intercept. -/
theorem average_eq {ν : Measure ℝ} (hi : Integrable (fun a : ℝ ↦ a) ν)
    (hγ : HasDerivAt γ (d : ℂ) 0) (h₀ : γ 0 = 0) (H : ℂ) (hr : denominator r ≠ 0) :
    Integrable (removed γ H r) ν ∧
    average γ ν H r = ((↑(∫ a, a ∂ν) : ℂ) * (2 * d)) * gammaSlope H r := by
  have he : removed γ H r = fun a : ℝ ↦ (a : ℂ) * (2 * d * gammaSlope H r) :=
    funext (removed_eq hγ h₀ H hr)
  have hi' : Integrable (fun a : ℝ ↦ (a : ℂ)) ν := hi.ofReal
  unfold average
  rw [he]
  refine ⟨hi'.mul_const _, ?_⟩
  rw [integral_mul_const, integral_complex_ofReal]
  ring

theorem average_deriv {ν : Measure ℝ} (hi : Integrable (fun a : ℝ ↦ a) ν)
    (hγ : HasDerivAt γ (d : ℂ) 0) (h₀ : γ 0 = 0) (H : ℂ) :
    HasDerivAt (average γ ν H) (principal d (∫ a, a ∂ν) H / 2) 0 := by
  let m := ∫ a, a ∂ν
  have hc : ∀ᶠ r in 𝓝 (0 : ℂ), denominator r ≠ 0 :=
    (denominator_deriv 0).continuousAt.eventually_ne (by simp [denominator])
  have he : average γ ν H =ᶠ[𝓝 (0 : ℂ)]
      fun r ↦ ((m : ℂ) * (2 * d)) * gammaSlope H r :=
    hc.mono fun _ hr ↦ (average_eq hi hγ h₀ H hr).2
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine ((gammaSlope_deriv_zero H).const_mul ((m : ℂ) * (2 * d))).congr_deriv ?_
  unfold m principal
  ring

open scoped ComplexOrder in
theorem trajectory_zero (g : ℝ) {a : ℝ} (ha : 0 < a) : trajectory g a 0 = 0 := by
  rw [trajectory, sub_zero, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ha.le),
    Complex.ofReal_re, sub_self, zero_div, mul_zero]

/-- The normalized forward value from the original derivative prescription
is exactly the principal expression used above. No derivative of a singular
integral or interchange of a limit with the λ integral occurs here. -/
theorem intercept_formula {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Icc (1 : ℝ) 2) {T : ℝ} (hT : 0 < T)
    (g : ℝ) (M : ℕ) (H : ℂ) :
    (2 : ℂ) * (↑((2 * √T / (√T + √(T - 0))) ^ (2 * M)) : ℂ) *
        deriv (average (trajectory g √T) ν H) 0 =
      principal (g / (4 * √T)) (∫ a, a ∂ν) H := by
  have ha := Real.sqrt_pos.mpr hT
  rw [beta_zero hT M, Complex.ofReal_one, mul_one,
    (average_deriv (mean_integrable hν) (trajectory_deriv g ha) (trajectory_zero g ha) H).deriv]
  ring

end Froissart.SeedForward
