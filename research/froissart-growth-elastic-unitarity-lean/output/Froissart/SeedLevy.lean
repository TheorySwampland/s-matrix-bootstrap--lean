/-
The proof of radius_mul_sinc below is adapted from TauCeti
Analysis/SpecialFunctions/Trigonometric/Sinc.lean, lines 63–66, e0c9948c.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in output/vendor/TauCeti.LICENSE.
Authors of the adapted lemma: The Tau Ceti contributors.
It is local to this module, renamed, and has no global simp attribute.
-/
module

public import Froissart.SeedLevyDerivative
public import Froissart.SeedMixture
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive angular differences of powers of W

The divided difference at iw is extended by the integral at zero frequency.
Every spin has a nonnegative coefficient. The monotone comparison holds in
the positive Legendre cone as well as in each individual projection.
-/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology ENNReal
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedLevy

abbrev mass (a : ℝ) (n : ℕ) := SeedMixture.mass (μ a n)

abbrev D (a : ℝ) (n : ℕ) := SeedMixture.D (μ a n)

variable {a k z : ℝ} {n m : ℕ}

theorem firstMoment (ha : 0 < a) (hn : 1 ≤ n) : SeedMixture.FirstMoment (μ a n) :=
  (integrable_radius ha hn).integrableOn

theorem mass_eq (ha : 0 < a) (hn : 1 ≤ n) :
    mass a n = Real.exp (-(n:ℝ) * Real.sqrt a) * ((n:ℝ) / Real.sqrt a) := by
  rw [mass,SeedMixture.mass_eq,restrict_Ici,first_moment_eq ha hn]
  ring

theorem posLimit (ha : 0 < a) (hn : 1 ≤ n) (k : ℝ) :
    Rate.PosLimit (mass a n) (D a n k) :=
  SeedMixture.posLimit (firstMoment ha hn) k

theorem pair_eq (ha : 0 < a) (hn : 1 ≤ n) (k : ℝ) (l : ℕ) :
    Rate.pair (D a n k) (legendre l) =
      2 * ∫ r in Ici (0:ℝ), r * (∑' i, SeedSquare.term l (k*r) i)^2 ∂μ a n :=
  SeedMixture.pair_eq (firstMoment ha hn) k l

theorem pair_nonneg (ha : 0 < a) (hn : 1 ≤ n) (k : ℝ) (l : ℕ) :
    0 ≤ Rate.pair (D a n k) (legendre l) :=
  SeedMixture.pair_nonneg (firstMoment ha hn) k l

private theorem mass_smul (c : ℝ≥0∞) (ν : Measure ℝ) :
    SeedMixture.mass (c • ν) = c.toReal * SeedMixture.mass ν := by
  unfold SeedMixture.mass
  rw [Measure.restrict_smul,integral_smul_measure,smul_eq_mul]

private theorem D_smul (c : ℝ≥0∞) (ν : Measure ℝ) (k : ℝ) :
    SeedMixture.D (c • ν) k = fun z ↦ c.toReal * SeedMixture.D ν k z := by
  funext z
  unfold SeedMixture.D
  rw [Measure.restrict_smul,integral_smul_measure,smul_eq_mul]

/-- This controls a signed difference by positive angular approximants.
There is no assertion of a pointwise order of the two functions. -/
theorem posLimit_sub (ha : 0 < a) (hn : 1 ≤ n) (hm : n ≤ m) (k : ℝ) :
    Rate.PosLimit ((m:ℝ)/n * mass a n - mass a m)
      (fun z ↦ (m:ℝ)/n * D a n k z - D a m k z) := by
  have h := SeedMixture.posLimit_sub_of_le (measure_le a hn hm)
    ((firstMoment ha hn).smul ENNReal.ofReal_ne_top) k
  rw [mass_smul,D_smul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (m:ℝ)/n)] at h
  exact h

theorem pair_le (ha : 0 < a) (hn : 1 ≤ n) (hm : n ≤ m) (k : ℝ) (l : ℕ) :
    Rate.pair (D a m k) (legendre l) ≤ (m:ℝ)/n * Rate.pair (D a n k) (legendre l) := by
  have h := SeedMixture.pair_mono_scaled ENNReal.ofReal_ne_top
    (measure_le a hn hm) (firstMoment ha hn) k l
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (m:ℝ)/n)] at h
  exact h

theorem mass_le (ha : 0 < a) (hn : 1 ≤ n) (hm : n ≤ m) :
    mass a m ≤ (m:ℝ)/n * mass a n :=
  sub_nonneg.mp (posLimit_sub ha hn hm 0).1

theorem mass_le_one (ha : 0 < a) (hn : 1 ≤ n) : mass a n ≤ (n:ℝ) * mass a 1 := by
  simpa only [Nat.cast_one,div_one] using mass_le ha (le_refl 1) hn

theorem posLimit_linear (ha : 0 < a) (hn : 1 ≤ n) (k : ℝ) :
    Rate.PosLimit ((n:ℝ) * mass a 1) (D a n k) := by
  obtain ⟨h₀,P,hP,hb,hl⟩ := posLimit ha hn k
  have h := mass_le_one ha hn
  exact ⟨h₀.trans h,P,hP,fun i z hz ↦ (hb i z hz).trans h,hl⟩

theorem D_bound (ha : 0 < a) (hn : 1 ≤ n) (k z : ℝ) :
    |D a n k z| ≤ (n:ℝ) * mass a 1 :=
  (SeedMixture.D_bound (firstMoment ha hn) k z).trans (mass_le_one ha hn)

/-- Radial frequency for the physical transfer t = (s-4)(z-1)/2,
with k = sqrt(s-4)/2. -/
def frequency (k z : ℝ) := 2*k*Real.sqrt ((1-z)/2)

def quotient (a : ℝ) (n : ℕ) (k z : ℝ) : ℂ :=
  (W a (iw (frequency k z)) ^ n - W a (-iw (frequency k z)) ^ n) / iw (frequency k z)

theorem frequency_pos (hk : 0 < k) (hz : z < 1) : 0 < frequency k z :=
  mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hz) (by norm_num)))

private theorem radius_mul_sinc (x : ℝ) : x * sinc x = sin x := by
  simpa [sinc_eq_dslope] using sub_smul_dslope sin 0 x

private theorem exponential_jump (w r : ℝ) :
    Complex.exp (iw w * r) - Complex.exp (-iw w * r) =
      iw w * (↑(2*r*Real.sinc (w*r)) : ℂ) := by
  rw [show iw w * r = (↑(w*r) : ℂ) * Complex.I by unfold iw; push_cast; ring,
    show -iw w * r = -(↑(w*r) : ℂ) * Complex.I by unfold iw; push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin, ← radius_mul_sinc]
  unfold iw
  push_cast
  ring

/-- This cross-multiplied identity also holds at the coincident endpoint. -/
theorem jump (ha : 0 < a) (hn : 1 ≤ n) (k z : ℝ) :
    W a (iw (frequency k z)) ^ n - W a (-iw (frequency k z)) ^ n =
      iw (frequency k z) * (D a n k z : ℂ) := by
  have hp : (iw (frequency k z)).re < a := by simpa [iw] using ha
  have hm : (-iw (frequency k z)).re < a := by simpa [iw] using ha
  rw [← laplace hn hp,← laplace hn hm,
    ← integral_sub (laplace_integrable hn hp) (laplace_integrable hn hm),
    D,SeedMixture.D,restrict_Ici,← integral_complex_ofReal,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [exponential_jump,show frequency k z * r = 2*(k*r)*Real.sqrt ((1-z)/2) by
    unfold frequency; ring]

theorem D_eq_of_ne (ha : 0 < a) (hn : 1 ≤ n) (hw : frequency k z ≠ 0) :
    (D a n k z : ℂ) = quotient a n k z := by
  rw [quotient,jump ha hn]
  exact (mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hw))).symm

theorem D_eq (ha : 0 < a) (hn : 1 ≤ n) (hk : 0 < k) (hz : z < 1) :
    (D a n k z : ℂ) =
      (W a (iw (frequency k z))^n - W a (-iw (frequency k z))^n) / iw (frequency k z) :=
  D_eq_of_ne ha hn (frequency_pos hk hz).ne'

theorem D_forward (a : ℝ) (n : ℕ) (k : ℝ) : D a n k 1 = mass a n :=
  SeedMixture.forward _ _

theorem D_zero_frequency (a : ℝ) (n : ℕ) (hw : frequency k z = 0) : D a n k z = mass a n := by
  have h (r : ℝ) : 2*(k*r)*Real.sqrt ((1-z)/2) = 0 := by
    rw [show 2*(k*r)*Real.sqrt ((1-z)/2) = frequency k z*r by unfold frequency; ring,
      hw,zero_mul]
  simp only [D,SeedMixture.D,mass,SeedMixture.mass,h,Real.sinc_zero,mul_one]

/-- Continuous representative of the divided difference on the entire angle interval. -/
def extended (a : ℝ) (n : ℕ) (k z : ℝ) : ℂ :=
  if frequency k z = 0 then (mass a n : ℂ) else quotient a n k z

theorem extended_eq (ha : 0 < a) (hn : 1 ≤ n) (k z : ℝ) :
    extended a n k z = (D a n k z : ℂ) := by
  unfold extended
  by_cases h : frequency k z = 0
  · rw [if_pos h,D_zero_frequency a n h]
  · rw [if_neg h]
    exact (D_eq_of_ne ha hn h).symm

theorem continuous_extended (ha : 0 < a) (hn : 1 ≤ n) (k : ℝ) : Continuous (extended a n k) := by
  rw [funext (extended_eq ha hn k)]
  exact Complex.continuous_ofReal.comp (SeedMixture.continuous_D (firstMoment ha hn) k)

theorem quotient_limit (ha : 0 < a) (hn : 1 ≤ n) (hk : 0 < k) :
    Tendsto (quotient a n k) (𝓝[<] 1) (𝓝 (mass a n : ℂ)) := by
  have h := (continuous_extended ha hn k).continuousWithinAt
    (x := 1) (s := Iio 1) |>.tendsto
  rw [extended_eq ha hn,D_forward] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun z hz ↦
    (extended_eq ha hn k z).trans (D_eq ha hn hk hz))

theorem posLimit_extended (ha : 0 < a) (hn : 1 ≤ n) (k : ℝ) :
    Rate.PosLimit (mass a n) (fun z ↦ (extended a n k z).re) :=
  (posLimit ha hn k).congr fun z _ ↦ by rw [extended_eq ha hn,Complex.ofReal_re]

theorem trajectory_jump (ha : 0 < a) (g k z : ℝ) :
    trajectory g a (iw (frequency k z)) - trajectory g a (-iw (frequency k z)) =
      iw (frequency k z) * (↑(g * D a 1 k z) : ℂ) := by
  have h := jump ha (le_refl 1) k z
  simp only [pow_one] at h
  rw [trajectory,trajectory,← mul_sub,sub_sub_sub_cancel_right,h,Complex.ofReal_mul]
  ring

theorem trajectory_posLimit (ha : 0 < a) {g : ℝ} (hg : 0 ≤ g) (k : ℝ) :
    Rate.PosLimit (g * mass a 1) (fun z ↦ g * D a 1 k z) :=
  (Rate.PosLimit.const hg).mul (posLimit ha (le_refl 1) k)

end Froissart.SeedLevy
