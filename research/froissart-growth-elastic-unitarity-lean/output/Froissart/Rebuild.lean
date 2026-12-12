module

public import Froissart.Inversion
public import Froissart.Floor
public import Froissart.RateReconstruction
public import Froissart.ScalarCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the reconstructed double discontinuity to the same completed amplitude

On two positive cuts the u coordinate is strictly negative. Schwarz reflection
therefore expresses the alternating double jump in terms of the imaginary
part of the normalized right jump with s on its upper bank. The compact
single-spectral lift contributes exactly zero double jump.
-/

@[expose] public section

noncomputable section

open Set Complex
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {A : Point → ℂ} {B D : Trace} {p ε x y s : ℝ}

theorem signed_double (h : AnalyticBlock p A B) (hx : 4 ≤ x) (hy : 4 ≤ y) :
    stJump B false (x,y) = (2 * I)^2 * ((transferJump B x y).im : ℂ) := by
  have hp : ((x:ℂ),(y:ℂ)) ∉ domain := fun h' => h' .s (by simpa [OnCut,coordinate] using hx)
  have hside (b : Bool) :
      star (B (bankSigns true b false) (x,y)) = B (bankSigns false (!b) false) (x,y) := by
    rw [Reconstruction.conjugate_bank h.boundary h.hermitian (bankSigns true b false) hp]
    simp only [Complex.star_def, Complex.conj_ofReal]
    refine bank_eq_of_open_lips h.boundary h.boundary hp ?_
    intro j _ hj
    cases j
    · rfl
    · rfl
    · simp [coordinate] at hj
      linarith
  have he : star (tJump B true false (x,y)) = -tJump B false false (x,y) := by
    rw [tJump,star_sub,hside,hside,tJump]
    exact (neg_sub _ _).symm
  rw [stJump, ← neg_neg (tJump B false false (x,y)), ← he, sub_neg_eq_add, transferJump]
  generalize tJump B true false (x,y) = z
  apply Complex.ext <;> simp [sq, Complex.div_im, Complex.normSq_apply] <;> ring_nf
  norm_num [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  <;> ring

theorem stJump_add (B D : Trace) (c : Bool) (p : Point) :
    stJump (B + D) c p = stJump B c p + stJump D c p := by
  simp only [stJump,tJump,Pi.add_apply]
  ring

theorem transferJump_scale_add (B D : Trace) (ε s t : ℝ) :
    transferJump (ε • B + D) s t = (ε:ℂ) * transferJump B s t + transferJump D s t := by
  simp only [transferJump,tJump,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  ring

namespace Model

open Scalar.Window
open Reconstruction (Family reconstructed compressedRows)

def field (ρ : ℝ → ℝ → ℝ) (Z : standard.Data) : Point → ℂ :=
  reconstructed (compressedRows (Rate.filtered ρ)) + standard.amplitude Z

def trace (ρ : ℝ → ℝ → ℝ) (Z : standard.Data) : Trace :=
  Rate.filteredBanks ρ + standard.trace Z

/-- Input regularity for a single unscaled set of spectral rows. -/
structure Input (ρ : ℝ → ℝ → ℝ) (μ C : ℝ) : Prop where
  family : Family (Rate.filtered ρ) (Rate.filteredChart ρ) μ C
  regular : Rate.RegularRows ρ
  delayed : Rate.DelayedRows ρ (144/7)
  positive : ∀ y : ℝ, 20 < y → ∀ x ∈ Icc (4:ℝ) 18, 0 ≤ ρ y x

variable {ρ : ℝ → ℝ → ℝ} {μ C : ℝ}

theorem Input.amplitude (h : Input ρ μ C) (Z : standard.Data) :
    Amplitude (2-μ) (field ρ Z) (trace ρ Z) := by
  have hrec := h.family.reconstruction
  have h₀ : Amplitude (2-μ) (reconstructed (compressedRows (Rate.filtered ρ)))
      (Rate.filteredBanks ρ) := ⟨hrec.2.2.1,hrec.2.2.2⟩
  exact h₀.add (standard.amplitude_spec Z hrec.1.le)

theorem Input.identify (h : Input ρ μ C) (Z : standard.Data)
    (hx : x ∈ Ioc (4:ℝ) (35/2)) (hy : 4 < y) :
    (transferJump (trace ρ Z) x y).im = ρ y x := by
  have hst := h.regular.light_double_jump h.family h.delayed
    (x := x) (y := y) ⟨hx.1.le, by linarith [hx.2]⟩ (by linarith [hx.2]) (by linarith) false
  have he := signed_double (h.amplitude Z).toAnalyticBlock hx.1.le hy.le
  have hh : stJump (trace ρ Z) false (x,y) = stJump (Rate.filteredBanks ρ) false (x,y) := by
    rw [trace,stJump_add, Scalar.Window.trace, stJump_channelBanks, add_zero]
  rw [hh,hst] at he
  exact ofReal_injective (mul_left_cancel₀
    (pow_ne_zero 2 (mul_ne_zero two_ne_zero I_ne_zero)) he.symm)

theorem Input.row (h : Input ρ μ C) (Z : standard.Data) (hs : 22 ≤ s) :
    Nonempty (FilteredRow (trace ρ Z) s 7) := by
  have hθ := Rate.fraction_mem (show 1 ≤ s by linarith)
  refine ⟨⟨Rate.degree s, Rate.fraction s, ρ s, ?_, hθ,
    h.regular.continuousOn (by linarith), h.positive s (by linarith), ?_, ?_⟩⟩
  · linarith only [Rate.degree_fraction s, hθ.1]
  · intro x hx
    exact (h.identify Z ⟨hx.1,by linarith [hx.2]⟩ (by linarith : 4 < s)).symm
  · intro t ht
    change (upperTrace (Rate.filteredBanks ρ) s t + upperTrace (standard.trace Z) s t).im = _
    rw [Complex.add_im, standard.high_no_absorption Z (by linarith [stop_standard]) ht, add_zero]
    exact h.regular.high_row h.family (by linarith) ht

/-- These equations are imposed on the actual right jump and on the actual
spectral rows, in the order energy y then transfer x. -/
structure Fixed (B : Trace) (ρ : ℝ → ℝ → ℝ) (Z : standard.Data) (ε : ℝ) : Prop where
  exact_row : ∀ x ∈ Ioc (4:ℝ) 17, ∀ y : ℝ, 4 < y →
    ρ y x = quadratic x (transferJump (ε • B + trace ρ Z) x) y
  extension : ∀ x ∈ Ioc (17:ℝ) (35/2), ∀ y : ℝ, 4 < y →
    quadratic x (transferJump (ε • B + trace ρ Z) x) y ≤ ρ y x
  phase : ∀ x ∈ Ioc (4:ℝ) 17, Quadrant (transferJump (ε • B + trace ρ Z) x)

/-- No angular inversion or high-energy row identity is assumed here. -/
theorem Input.coupled (h : Input ρ μ C) {Z : standard.Data}
    (ha : Amplitude (2-μ) A B) (hfix : Fixed B ρ Z ε)
    (hs : ∀ s ∈ Ioc (4:ℝ) (35/2), (partialWave (ε • B + trace ρ Z) 0 s).im -
      ‖partialWave (ε • B + trace ρ Z) 0 s‖ ^ 2 = ε * (partialWave B 0 s).im) :
    Coupled (2-μ) ε 7 B (field ρ Z) (trace ρ Z) := by
  have hb := h.amplitude Z
  have hg := h.family.reconstruction
  refine ⟨hb,LowInput.of_defect ha hb hg.1.le hg.2.1 hs ?_ ?_,hfix.phase,fun _ => h.row Z⟩
  · intro x hx y hy
    rw [difference,h.identify Z ⟨hx.1,by linarith [hx.2]⟩ hy,hfix.exact_row x hx y hy,sub_self]
  · intro x hx y hy
    rw [difference,h.identify Z ⟨by linarith [hx.1],hx.2⟩ hy]
    exact sub_nonneg.mpr (hfix.extension x hx y hy)

end Model

end Froissart
