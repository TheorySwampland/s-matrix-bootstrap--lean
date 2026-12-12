module

public import Froissart.SeedEllipseCore
public import Froissart.EllipseExtension
public import Froissart.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contour estimates in a delayed transfer strip

The optical summand has both transfer cuts at 19 or later. The comparison
ellipse has vertex 17.1 so that the same exponential is available in the
background lower bound. The latter uses a separate threshold at 17.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedEllipse

open Set
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {s r τ T K p : ℝ} {g : ℂ → ℂ} {A G : Point → ℂ} {B : Bank → Point → ℂ}

/-- The two real-part inequalities hold on the entire closed ellipse. -/
theorem mapsTo_strip (hs : 4 ≤ s) (hv : ellipseVertex s r < T) :
    MapsTo (transferOfCos s) {z | ellipseRadius z ≤ r + r⁻¹} (transferStrip s T) := by
  intro z hz
  obtain ⟨ht, hu⟩ := ellipseVertex_bound hs hz
  exact ⟨ht.trans_lt hv, hu.trans_lt hv⟩

theorem analytic_closed (hs : 4 < s) (hτ : 0 ≤ τ) (hcut : τ < T)
    (ha : AnalyticOnNhd ℂ g (transferStrip s T)) :
    AnalyticOnNhd ℂ (g ∘ transferOfCos s)
      {z | ellipseRadius z ≤ ellipseScale s τ + (ellipseScale s τ)⁻¹} := by
  have hv := (ellipseVertex_ellipseScale hs hτ).trans_lt hcut
  intro z hz
  exact (ha _ (mapsTo_strip hs.le hv hz)).comp
    (show AnalyticAt ℂ (transferOfCos s) z by unfold transferOfCos; fun_prop)

/-- The summand need not be invariant under any permutation. -/
theorem wave_le_maximum (hs : 35 / 2 ≤ s) (ha : AnalyticOnNhd ℂ g (transferStrip s 19))
    (hK : 0 ≤ K) (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖g (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K) (n : ℕ) :
    ‖wave g n s‖ ≤ 6 * K * s / vertex * Real.exp (-(n : ℝ) * Rate.α s vertex) :=
  wave_le_closed hs vertex_pos le_rfl
    (analytic_closed (by linarith) vertex_pos.le vertex_mem.2 ha) hK hb n

theorem wave_le_high (hs : 35 / 2 ≤ s) (ha : AnalyticOnNhd ℂ g (transferStrip s 19))
    (hK : 0 ≤ K) (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖g (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K / s ^ 3) (n : ℕ) :
    ‖wave g n s‖ ≤ (6 * K / vertex) / s ^ 2 * Real.exp (-(n : ℝ) * Rate.α s vertex) :=
  wave_le_high_closed hs vertex_pos le_rfl
    (analytic_closed (by linarith) vertex_pos.le vertex_mem.2 ha) hK hb n

/-- The continuation at an artificial cut gives the original upper-bank value.
The contour hypothesis is imposed on that very value. -/
theorem partialWave_le_maximum (hg : UpperExtension 19 A G) (h : HasBankValues A B)
    (hs : 35 / 2 ≤ s) (hK : 0 ≤ K) (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖bankSlice B (fun _ => true) s (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K)
    (n : ℕ) :
    ‖partialWave B n s‖ ≤ 6 * K * s / vertex * Real.exp (-(n : ℝ) * Rate.α s vertex) := by
  have hs₄ : 4 ≤ s := by linarith
  rw [← wave_bankSlice B n hs₄]
  exact wave_le_maximum hs (hg.analytic h hs₄) hK hb n

theorem partialWave_le_high (hg : UpperExtension 19 A G) (h : HasBankValues A B)
    (hs : 35 / 2 ≤ s) (hK : 0 ≤ K) (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖bankSlice B (fun _ => true) s (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K / s ^ 3)
    (n : ℕ) :
    ‖partialWave B n s‖ ≤ (6 * K / vertex) / s ^ 2 * Real.exp (-(n : ℝ) * Rate.α s vertex) := by
  have hs₄ : 4 ≤ s := by linarith
  rw [← wave_bankSlice B n hs₄]
  exact wave_le_high hs (hg.analytic h hs₄) hK hb n

/-- A single K controls the original bank for every s and angle in the compact band.
The bound itself only needs the polynomial growth and bank limits. -/
theorem compact_maximum (_hg : UpperExtension 19 A G) (h : Amplitude p A B) (Y : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (35 / 2) Y, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖bankSlice B (fun _ => true) s (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := compact_maximum_of_block h.toAnalyticBlock Y
  exact ⟨K, hK, fun s hs θ _ => hb s hs (fun _ => true) θ⟩

/-- The all-spin compact estimate also applies before permutation symmetrization. -/
theorem partialWave_le_compact_block (hg : UpperExtension 19 A G)
    (h : AnalyticBlock p A B) (Y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (35 / 2) Y, ∀ n : ℕ,
      ‖partialWave B n s‖ ≤ C * Real.exp (-(n : ℝ) * Rate.α s vertex) := by
  obtain ⟨K, hK, hb⟩ := compact_maximum_of_block h Y
  refine ⟨6 * K * |Y| / vertex, div_nonneg (by positivity) vertex_pos.le, ?_⟩
  intro s hs n
  refine (partialWave_le_maximum hg h.boundary hs.1 hK
    (fun θ _ => hb s hs (fun _ => true) θ) n).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hs.2.trans (le_abs_self Y)) (by positivity)) vertex_pos.le)
    (Real.exp_pos _).le

theorem partialWave_le_compact (hg : UpperExtension 19 A G) (h : Amplitude p A B) (Y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (35 / 2) Y, ∀ n : ℕ,
      ‖partialWave B n s‖ ≤ C * Real.exp (-(n : ℝ) * Rate.α s vertex) :=
  partialWave_le_compact_block hg h.toAnalyticBlock Y

end Froissart.SeedEllipse
