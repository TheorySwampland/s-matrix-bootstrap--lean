module

public import Froissart.SeedEllipseSlope
public import Froissart.SeedEllipseComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Background comparison with the explicit crossed optical integral

The two bounded trajectory arguments may depend on the energy. The
constant in the crossed-wave bound is independent of both arguments.
The direct-sector and physical splitting hypotheses refer to the actual
boundary trace and to a single function on the physical interval.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedEllipse

open Set MeasureTheory

variable (f : Slope)
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Retain the full s⁻⁵ obtained from the crossed contour for M = 8. -/
theorem exists_crossed_wave_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {u v : ℝ → ℂ}, Parameter ν u → Parameter ν v →
      ∀ s : ℝ, 19 ≤ s → ∀ n : ℕ, ‖wave (crossed f ν u v s) n s‖ ≤
        R / s ^ 5 * Real.exp (-(n : ℝ) * Rate.α s vertex) := by
  obtain ⟨K, hK, hb⟩ := exists_crossed_bound f ν
  refine ⟨6 * K / vertex, div_nonneg (by positivity) vertex_pos.le, ?_⟩
  intro u v hu hv s hs n
  have hs₀ : 0 < s := by linarith
  have hv₀ := vertex_pos
  refine (wave_le_maximum (by linarith : 35 / 2 ≤ s) (crossed_analytic f hu hv s)
    (div_nonneg hK (pow_nonneg hs₀.le 6)) (fun θ _ => hb hu hv s hs θ) n).trans_eq ?_
  rw [show 6 * (K / s ^ 6) * s / vertex = 6 * K / vertex / s ^ 5 by field_simp <;> ring]

variable {A G : Point → ℂ} {B : Trace} {p Y M C : ℝ}

/-- The direct pair supplies a bounded sector only in the high-energy
region. The crossed summand, the compact band and low-energy reality are
all handled by the analytic inputs. -/
theorem comparison_of_crossed (hg : UpperExtension 19 A G) (h : Amplitude p A B)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hY : 19 ≤ Y) (hM : 0 ≤ M)
    {u v : ℝ → ℝ → ℂ} (hu : ∀ s : ℝ, Y < s → Parameter ν (u s))
    (hv : ∀ s : ℝ, Y < s → Parameter ν (v s)) {d : ℝ → ℂ → ℂ}
    (he : ∀ s : ℝ, Y < s → ∀ t ∈ Icc (4 - s) 0,
      upperTrace B s t = d s t + crossed f ν (u s) (v s) s t)
    (hd : ∀ s : ℝ, Y < s → ∀ n : ℕ, Even n →
      0 ≤ (wave (d s) n s).im ∧ (wave (d s) n s).im ≤ M ∧
        |(wave (d s) n s).re| ≤ C * (wave (d s) n s).im) :
    ∃ k D E : ℝ, Background.Comparison B k D E := by
  obtain ⟨K, hK, hb⟩ := exists_crossed_bound f ν
  refine comparison_of_terms hg h (by linarith : 35 / 2 ≤ Y) hM hK
    (C := C) (d := d) (w := fun s => crossed f ν (u s) (v s) s)
    (fun s hs => crossed_analytic f (hu s hs) (hv s hs) s) ?_ he hd
  intro s hs θ _
  have hs₁ : 1 ≤ s := by linarith
  have hs₀ := zero_lt_one.trans_le hs₁
  exact (hb (hu s hs) (hv s hs) s (hY.trans hs.le) θ).trans
    (div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_right₀ hs₁ (by norm_num)))

end Froissart.SeedEllipse
