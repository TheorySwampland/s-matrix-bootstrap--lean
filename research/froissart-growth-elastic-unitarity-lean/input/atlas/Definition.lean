module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-! The unit-mass two-variable Mandelstam domain and scalar partial waves of Atlas 61.
Kupsch, arXiv:0801.4871v3, §2, fixes the crossing, partial-wave and optical-theorem
normalizations. The Atlas entry specifies local Hölder regularity up to the cut endpoints. -/

@[expose] public section

namespace ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

open Filter Set
open scoped Topology Interval

/-- The two independent complex Mandelstam variables `(s,t)`. -/
abbrev Point : Type := ℂ × ℂ

/-- The three channels in the mass-one identity `s+t+u=4`. -/
inductive Channel | s | t | u

/-- Evaluate the indicated Mandelstam coordinate at `(s,t)`. -/
def coordinate : Channel → Point → ℂ
  | .s, p => p.1
  | .t, p => p.2
  | .u, p => 4 - p.1 - p.2

/-- The two-particle cut, including its threshold. -/
def OnCut (z : ℂ) : Prop := z.im = 0 ∧ 4 ≤ z.re

/-- Remove the cut in each of the three channels. -/
def domain : Set Point := {p | ∀ j, ¬OnCut (coordinate j p)}

/-- A label chooses the upper (`true`) or lower (`false`) bank of each cut meeting a point. -/
abbrev Bank : Type := Channel → Bool

/-- The closed half-plane adjacent to one side of the real axis. -/
def OnSide (upper : Bool) (z : ℂ) : Prop := if upper then 0 ≤ z.im else z.im ≤ 0

/-- Approach `p` inside the analytic domain from the indicated sides of its incident cuts.
Coordinates off their cuts may vary freely. In particular labels on these coordinates leave
this approach filter unchanged. -/
def approachSet (b : Bank) (p : Point) : Set Point :=
  {q | q ∈ domain ∧ ∀ j, OnCut (coordinate j p) → OnSide (b j) (coordinate j q)}

/-- A closed piece of the `j`-channel boundary bank, in `(s,t)` coordinates. Imaginary
half-planes chart the bank and separate the two lips wherever a second cut is met. -/
def closedFace (j : Channel) (b : Bank) : Set Point :=
  {p | OnCut (coordinate j p) ∧ ∀ k, OnSide (b k) (coordinate k p)}

/-- The value on every lip is a limit of the same analytic amplitude. On each closed
bank piece use one common exponent and a constant that may depend on the compact set. -/
structure HasBankValues (A : Point → ℂ) (B : Bank → Point → ℂ) : Prop where
  /-- A single interior amplitude has the assigned limit on every incident bank. -/
  limit : ∀ b p, p ∉ domain → Tendsto A (𝓝[approachSet b p] p) (𝓝 (B b p))
  /-- A common exponent controls all compact bank pieces, with a separate constant on each. -/
  holder : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 2 ∧
    ∀ j b (K : Set Point), K ⊆ closedFace j b → IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, dist (B b x) (B b y) ≤ C * dist x y ^ μ

/-- `A(s+i0,t)` in the physical strip `4−s ≤ t ≤ 0`, where only the `s` cut is met. -/
def upperTrace (B : Bank → Point → ℂ) (s t : ℝ) : ℂ := B (fun _ => true) (s, t)

/-- The ordinary Legendre polynomial `Pₗ(z)` with `Pₗ(1)=1`. Mathlib's shifted
polynomial is `Pₗ(1−2x)`, with constant coefficient one. -/
noncomputable def legendre (l : ℕ) (z : ℝ) : ℝ :=
  Polynomial.aeval ((1 - z) / 2) (Polynomial.shiftedLegendre l)

/-- The partial wave in Kupsch's normalization, integrated in momentum transfer. -/
noncomputable def partialWave (B : Bank → Point → ℂ) (l : ℕ) (s : ℝ) : ℂ :=
  (∫ t in (4 - s)..0, upperTrace B s t * (legendre l (1 + 2 * t / (s - 4)) : ℂ)) /
    (2 * Real.sqrt (s * (s - 4)) : ℝ)

/-- The total cross section from the upper-bank forward optical theorem. -/
noncomputable def crossSection (B : Bank → Point → ℂ) (s : ℝ) : ℝ :=
  8 * Real.pi * (upperTrace B s 0).im / Real.sqrt (s * (s - 4))

/-- Kupsch's assumptions 1–5, with the bank regularity and threshold prescriptions
of Atlas 61. The two adjacent transpositions generate the full crossing group. -/
structure Admissible (A : Point → ℂ) (B : Bank → Point → ℂ) : Prop where
  /-- The amplitude is holomorphic in the two independent complex variables. -/
  holomorphic : DifferentiableOn ℂ A domain
  /-- Complex conjugation of both Mandelstam variables conjugates the amplitude. -/
  hermitian : ∀ p ∈ domain, A (star p.1, star p.2) = star (A p)
  /-- The exchanges of s with t and t with u generate invariance under all permutations. -/
  crossing : ∀ p ∈ domain, A p = A (p.2, p.1) ∧ A p = A (p.1, coordinate .u p)
  /-- One positive coefficient and exponent bound the amplitude throughout the domain. -/
  polynomialBound : ∃ C n : ℝ, 0 < C ∧ 0 < n ∧
    ∀ p ∈ domain, ‖A p‖ ≤ C * (1 + ‖p.1‖ + ‖p.2‖) ^ n
  /-- Cut values, including finite thresholds, satisfy the bank limits and Hölder bounds. -/
  boundary : HasBankValues A B
  /-- Every partial wave obeys the elastic identity up to the first inelastic threshold. -/
  elastic : ∀ l s, 4 < s → s ≤ 16 → (partialWave B l s).im = ‖partialWave B l s‖ ^ 2
  /-- Above that threshold every partial wave lies in the unitarity disk. -/
  inelastic : ∀ l s, 16 < s → ‖partialWave B l s‖ ^ 2 ≤ (partialWave B l s).im ∧
    (partialWave B l s).im ≤ 1
  /-- Every partial wave tends to zero from above at four and is continuous at sixteen. -/
  threshold : ∀ l, Tendsto (partialWave B l) (𝓝[>] 4) (𝓝 0) ∧ ContinuousAt (partialWave B l) 16

end ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
