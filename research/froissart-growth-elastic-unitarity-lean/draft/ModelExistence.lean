module

public import Froissart.PhaseBand
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction from a family of solved equations

The spectral data and a compact scalar source replace the wave inequalities
and the contour-mass assumptions. All reconstructions below use those two
data at the selected value of the coupling.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Model

open Scalar.Window

/-- Analytic and quantitative inputs required of the seed alone. -/
structure Seed (A H : Point → ℂ) (B : Trace) (K c q : ℝ) : Prop where
  amplitude : Amplitude order A B
  extension : UpperExtension 17 A H
  input : SeedInput B K
  threshold : 0 < (upperTrace B 4 0).re
  strict : ∀ s : ℝ, 17 < s → ∀ n : ℕ, Even n → 0 < (partialWave B n s).im
  early : ∀ s ∈ Icc (35/2:ℝ) 22, ∀ n : ℕ, Even n →
    q * exp (-(n:ℝ) * Rate.α s (171/10)) ≤ (partialWave B n s).im
  positive : 0 < q
  coefficient : 0 < c
  optical : Tendsto (fun s => crossSection B s / (log s)^2) atTop (𝓝 c)

/-- The equations to be solved for the two small unknowns. -/
structure Equations (B : Trace) (M L ε : ℝ) (f : ℝ → ℝ → ℝ) (Z : standard.Data) : Prop where
  control : Controlled f Z M L ε
  high : UpperSigns f
  fixed : Fixed B (Rate.weighted f) Z ε
  scalar : ∀ s ∈ Ioc (4:ℝ) (35/2),
    (partialWave (ε • B + trace (Rate.weighted f) Z) 0 s).im -
      ‖partialWave (ε • B + trace (Rate.weighted f) Z) 0 s‖^2 = ε * (partialWave B 0 s).im

variable {A H : Point → ℂ} {B : Trace} {K c q M L ε s R : ℝ}
  {f : ℝ → ℝ → ℝ} {Z : standard.Data}

theorem Equations.coupled (a : Seed A H B K c q) (h : Equations B M L ε f Z) :
    Coupled order ε 7 B (field (Rate.weighted f) Z) (trace (Rate.weighted f) Z) :=
  h.control.input.coupled a.amplitude h.fixed h.scalar

theorem Equations.scalar_elastic (a : Seed A H B K c q) (h : Equations B M L ε f Z)
    (hs : s ∈ Ioc (4:ℝ) 5) :
    (partialWave (ε • B + trace (Rate.weighted f) Z) 0 s).im =
      ‖partialWave (ε • B + trace (Rate.weighted f) Z) 0 s‖^2 := by
  have hd := h.scalar s ⟨hs.1,by linarith [hs.2]⟩
  rw [a.input.real s ⟨hs.1,by linarith [hs.2]⟩ 0 even_zero,mul_zero] at hd
  exact sub_eq_zero.mp hd

variable {ρ : ℝ → ℝ → ℝ → ℝ} {D : ℝ → standard.Data}

def correction (ρ : ℝ → ℝ → ℝ → ℝ) (D : ℝ → standard.Data) (ε : ℝ) :=
  trace (Rate.weighted (ρ ε)) (D ε)

theorem small_interval (hR : 0 < R) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 R :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hR))

theorem Seed.early_band (a : Seed A H B K c q) (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (heq : ∀ ε ∈ Ioc 0 R, Equations B M L ε (ρ ε) (D ε)) :
    Nonempty (Early B (correction ρ D)) := by
  refine ⟨⟨q,budget M L 22,signedCost M L,a.positive,budget_nonneg hM hL _,
    signedCost_nonneg hM hL,fun s hs => a.early s ⟨hs.1.le,hs.2⟩,?_⟩⟩
  filter_upwards [small_interval hR] with ε he s hs
  have hh := (heq ε he).control
  exact ⟨hh.contour (by linarith [hs.1]) hs.2 (by norm_num) (by norm_num),hh.signed hM hL hs⟩

theorem Seed.late_band (a : Seed A H B K c q) (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (heq : ∀ ε ∈ Ioc 0 R, Equations B M L ε (ρ ε) (D ε)) :
    Nonempty (Late B (correction ρ D)) := by
  obtain ⟨δ,ε₀,b,hδ,hδ',he₀,hb,hfloor⟩ :=
    exists_uniform_sWave_re_floor a.amplitude.boundary a.threshold (budget_nonneg hM hL 5)
  let η := min (δ/2) (1/100)
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη' : η ≤ δ/2 := min_le_left _ _
  refine ⟨⟨2*b^2,η,by positivity,hη,min_le_right _ _,
    fun s hs => a.strict s (by linarith),?_,?_⟩⟩
  · filter_upwards [small_interval hR,small_interval he₀] with ε he he' x hx t ht
    have ht₁ : t ∈ Ioc (4:ℝ) 5 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht₂ : t ∈ Icc 4 (4+δ) := ⟨ht₁.1.le,by linarith [ht.2]⟩
    have h := heq ε he
    have hfull := (a.amplitude.smul ε).add (h.coupled a).amplitude
    have hr := hfloor ε he' t ht₂ hfull.boundary (by
      intro y hy
      change ‖upperTrace (ε • B + correction ρ D ε) t y - _‖ ≤ _
      have hsum : upperTrace (ε • B + correction ρ D ε) t y =
          (ε:ℂ)*upperTrace B t y + upperTrace (correction ρ D ε) t y := by
        simp only [upperTrace,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
      rw [hsum,add_sub_cancel_left]
      exact h.control.physical ⟨ht₁.1.le,ht₁.2⟩ hy)
    have hi := (sWave_floor_of_elastic ht₁.1 hb.le he.1.le hr (h.scalar_elastic a ht₁)).2
    have hxl : x ∈ Icc (4:ℝ) 17 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact hi.trans (h.control.input.threshold _ a.amplitude ht₁ he.1.le
      ⟨by linarith [hx.1],hxl.2⟩
      (a.input.feedback_nonneg a.amplitude a.extension ht₁.1 hxl)
      (a.input.real t ⟨ht₁.1,by linarith [ht₁.2]⟩ 0 even_zero))
  · intro S hS
    refine ⟨budget M L S,budget_nonneg hM hL _,?_⟩
    filter_upwards [small_interval hR] with ε he s hs
    exact (heq ε he).control.contour (by linarith [hs.1]) hs.2
      (by norm_num [Rate.compactContour]) (by norm_num [Rate.compactContour])

/-- Only a seed and the two coupled equations with bounds on their source
norms are used here. -/
theorem exists_of_spectra (a : Seed A H B K c q) (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (h : ∀ ε ∈ Ioc 0 R, ∃ f : ℝ → ℝ → ℝ, ∃ Z : standard.Data, Equations B M L ε f Z) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  have hall (ε : ℝ) : ∃ f : ℝ → ℝ → ℝ, ∃ Z : standard.Data,
      ε ∈ Ioc 0 R → Equations B M L ε f Z := by
    by_cases he : ε ∈ Ioc 0 R
    · obtain ⟨f,Z,hf⟩ := h ε he
      exact ⟨f,Z,fun _ => hf⟩
    exact ⟨0,0,fun h => (he h).elim⟩
  choose ρ D heq using hall
  obtain ⟨he⟩ := a.early_band hR hM hL heq
  obtain ⟨hl⟩ := a.late_band hR hM hL heq
  refine exists_of_bands (p := order) (M := 1) (C := Reconstruction.filterMassCost standard M L)
    (F := fun ε => field (Rate.weighted (ρ ε)) (D ε)) (G := correction ρ D)
    (by norm_num [order,ν,Rate.chartOrder]) (by norm_num [order,ν,Rate.chartOrder])
    hR a.amplitude a.input a.coefficient a.optical (fun ε hx => (heq ε hx).coupled a) he hl ?_ ?_
  · filter_upwards [eventually_gt_atTop 20] with s hs ε hx x hxl
    have hx' : x ∈ Icc (4:ℝ) 17 := by
      unfold Rate.b at hxl
      exact ⟨by linarith [hxl.1],by linarith [hxl.2]⟩
    exact high_forward a.amplitude a.input a.extension hx.1.le (heq ε hx).high _ hs hx'
  · filter_upwards [eventually_ge_atTop (2 * Rate.c - Rate.τ)] with s hs ε hx
    exact (heq ε hx).control.mass hM hs

end Froissart.Model
