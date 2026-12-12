module

public import ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.Definition
public import Froissart.BoundaryHolder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bank regularity and the elastic thresholds

The all-upper bank piece along the real s cut includes all real t, including its
intersections with the other cuts. This allows the fixed-interval integral to be
handled as a continuous parametric integral with no extrapolation outside the banks.
-/

@[expose] public section

namespace Froissart

open Filter Set MeasureTheory
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

/-- Every compact Hölder bank is continuous up to its face intersections. -/
theorem continuousOn_closedFace (h : HasBankValues A B) (j : Channel) (b : Bank) :
    ContinuousOn (B b) (closedFace j b) := by
  obtain ⟨μ, hμ, _, hH⟩ := h.holder
  exact CompactHolder.continuousOn (μ := μ) (hH j b) hμ

/-- The fixed bank in the optical theorem and the partial waves. -/
theorem continuousOn_upperTrace (h : HasBankValues A B) :
    ContinuousOn (fun p : ℝ × ℝ ↦ upperTrace B p.1 p.2) {p | 4 ≤ p.1} := by
  refine (continuousOn_closedFace h .s (fun _ ↦ true)).comp
    (f := fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) (by fun_prop) ?_
  intro p hp
  refine ⟨by simpa [OnCut, coordinate] using hp, ?_⟩
  intro j
  cases j <;> simp [coordinate, OnSide]

theorem continuous_upperTrace (h : HasBankValues A B) {s : ℝ} (hs : 4 ≤ s) :
    Continuous (upperTrace B s) :=
  (continuousOn_upperTrace h).comp_continuous (f := fun t : ℝ ↦ (s, t))
    (by fun_prop) (fun _ ↦ hs)

theorem continuous_legendre (l : ℕ) : Continuous (legendre l) :=
  (Polynomial.shiftedLegendre l).continuous_aeval.comp
    (show Continuous fun z : ℝ ↦ (1 - z) / 2 by fun_prop)

/-- In particular, Lean's totalized integral always agrees with an integrable
projection on the physical interval, even at the coincident endpoints. -/
theorem partialWave_intervalIntegrable (h : HasBankValues A B) (l : ℕ) {s : ℝ}
    (hs : 4 ≤ s) :
    IntervalIntegrable
      (fun t ↦ upperTrace B s t * (legendre l (1 + 2 * t / (s - 4)) : ℂ))
      volume (4 - s) 0 := by
  apply Continuous.intervalIntegrable
  exact (continuous_upperTrace h hs).mul
    (Complex.continuous_ofReal.comp ((continuous_legendre l).comp
      (show Continuous fun t : ℝ ↦ 1 + 2 * t / (s - 4) by fun_prop)))

/-- The collapsed interval at threshold has integral zero. -/
@[simp] theorem partialWave_four (B : Bank → Point → ℂ) (l : ℕ) :
    partialWave B l 4 = 0 := by
  simp [partialWave]

private theorem phaseSpace_factor {s : ℝ} (hs : 4 < s) :
    ((s - 4) / 2) / (2 * Real.sqrt (s * (s - 4))) = Real.sqrt ((s - 4) / s) / 4 := by
  have hs₀ : 0 < s := by linarith
  have hs₄ : 0 < s - 4 := sub_pos.mpr hs
  rw [Real.sqrt_mul hs₀.le, Real.sqrt_div hs₄.le]
  have hsqrt : 0 < Real.sqrt s := by positivity
  have hsqrt₄ : 0 < Real.sqrt (s - 4) := by positivity
  field_simp
  nlinarith [Real.sq_sqrt hs₄.le]

/-- Change variables to cos θ, preserving the precise Kupsch normalization.
This algebraic identity also holds for totalized integrals. -/
theorem partialWave_rescale (B : Bank → Point → ℂ) (l : ℕ) {s : ℝ} (hs : 4 ≤ s) :
    partialWave B l s = (↑(Real.sqrt ((s - 4) / s) / 4) : ℂ) *
      ∫ z in (-1 : ℝ)..1, upperTrace B s ((s - 4) / 2 * (z - 1)) * (legendre l z : ℂ) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hs₄ := (sub_pos.mpr hs).ne'
  let f : ℝ → ℂ := fun t ↦ upperTrace B s t * (legendre l (1 + 2 * t / (s - 4)) : ℂ)
  have hchange := intervalIntegral.smul_integral_comp_mul_sub (a := -1) (b := 1)
    f ((s - 4) / 2) ((s - 4) / 2)
  rw [show (s - 4) / 2 * -1 - (s - 4) / 2 = 4 - s by ring,
      show (s - 4) / 2 * 1 - (s - 4) / 2 = 0 by ring] at hchange
  have hf (z : ℝ) : f ((s - 4) / 2 * z - (s - 4) / 2) =
      upperTrace B s ((s - 4) / 2 * (z - 1)) * (legendre l z : ℂ) := by
    dsimp only [f]
    rw [show 1 + 2 * ((s - 4) / 2 * z - (s - 4) / 2) / (s - 4) = z by
          field_simp
          ring,
        show (s - 4) / 2 * z - (s - 4) / 2 = (s - 4) / 2 * (z - 1) by ring]
  simp_rw [hf] at hchange
  change (∫ t in (4 - s)..0, f t) / (↑(2 * Real.sqrt (s * (s - 4))) : ℂ) = _
  rw [← hchange, Complex.real_smul, ← phaseSpace_factor hs,
    Complex.ofReal_div ((s - 4) / 2) (2 * Real.sqrt (s * (s - 4)))]
  ring

/-- Continuity on the entire closed physical energy range, for each spin. -/
theorem continuousOn_partialWave (h : HasBankValues A B) (l : ℕ) :
    ContinuousOn (partialWave B l) (Ici 4) := by
  let f : Ici (4 : ℝ) → ℝ → ℂ := fun s z ↦
    upperTrace B s ((s - 4 : ℝ) / 2 * (z - 1)) * (legendre l z : ℂ)
  have hf : Continuous (Function.uncurry f) := by
    have ht := (continuousOn_upperTrace h).comp_continuous
      (f := fun p : Ici (4 : ℝ) × ℝ ↦
        ((p.1 : ℝ), ((p.1 : ℝ) - 4) / 2 * (p.2 - 1)))
      (by fun_prop) (fun p ↦ p.1.property)
    exact ht.mul (Complex.continuous_ofReal.comp ((continuous_legendre l).comp continuous_snd))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf (-1) 1
  have hc : Continuous (fun s : Ici (4 : ℝ) ↦
      (↑(Real.sqrt (((s : ℝ) - 4) / (s : ℝ)) / 4) : ℂ)) := by
    have hn : ∀ s : Ici (4 : ℝ), (s : ℝ) ≠ 0 :=
      fun s ↦ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) s.property).ne'
    fun_prop (disch := apply hn)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hc.mul hi).congr fun s ↦ (partialWave_rescale B l s.property).symm

/-- The full threshold field of the pinned statement follows from its bank regularity. -/
theorem partialWave_threshold (h : HasBankValues A B) (l : ℕ) :
    Tendsto (partialWave B l) (𝓝[>] 4) (𝓝 0) ∧ ContinuousAt (partialWave B l) 16 := by
  have hc := continuousOn_partialWave h l
  constructor
  · simpa only [ContinuousWithinAt, partialWave_four] using
      (hc 4 self_mem_Ici).mono Ioi_subset_Ici_self
  · exact hc.continuousAt (Ici_mem_nhds (by norm_num : (4 : ℝ) < 16))

end Froissart
