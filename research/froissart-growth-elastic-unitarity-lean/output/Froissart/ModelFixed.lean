module

public import Froissart.ModelExistence
public import Froissart.ScalarCoupled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construct the spectral family by a contraction on the supported positive cone

The analytic estimates for the kernel, the seed and the linear feedback are
separate mathematical obligations. The sign of the nonlinear map is derived
before choosing the fixed point. The coefficient of the radius is chosen
before the Lipschitz constants for the fixed extension.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Model

open Scalar.Window
open Scalar.Coupled
open Profile (State Kernel cone)

/-- The scalar variable always belongs to the physical weighted window. -/
abbrev W := Scalar.weight standard.μ standard.H

def liftSize (L : ℝ) := 8 * (1 + ‖W‖) * L^2 + L

def coreSize (Q : Kernel) (B K : ℝ) :=
  Rate.extensionCost K (Rate.bufferSize K 0) * ballCoeff Q B

def profile (Q : Kernel) (B K ε : ℝ) (q : State) :=
  Profile.data (ballCoeff Q B * ε^2) (Rate.bufferSize K 0) q

def σ (Q : Kernel) (B K ε : ℝ) (q : State) := Rate.weighted (profile Q B K ε q)

variable {A H : Point → ℂ} {B : Trace} {K c b J r L ε : ℝ}
  {Q : Kernel} {U : standard.Data →L[ℝ] Profile.Input} {q : State} {Z : standard.Data}

/-- Each input is evaluated on a trial state. The equations for b, d and e
in the original wave normalization are also recorded. -/
structure Trial (B : Trace) (Q : Kernel) (U : standard.Data →L[ℝ] Profile.Input)
    (r J L ε : ℝ) where
  e : standard.Data
  b : State → standard.Data
  d : State → standard.Data
  base : State → Profile.Input
  e_bound : ‖e‖ ≤ L * ε
  b_bound : ∀ q ∈ region Q r ε cone, ‖b q - standard.T (d q)‖ ≤ L * ε
  d_bound : ∀ q ∈ region Q r ε cone, ‖d q‖ ≤ L * ε^2
  base_bound : ∀ q ∈ region Q r ε cone, ‖base q‖ ≤ r * ε + L * ε^2
  lip : ∀ q ∈ region Q r ε cone, ∀ q' ∈ region Q r ε cone,
    ‖b q - b q'‖ ≤ L * ‖q - q'‖ ∧ ‖d q - d q'‖ ≤ L * ‖q - q'‖ ∧
    ‖base q - base q'‖ ≤ L * ‖q - q'‖
  wave : ∀ q ∈ region Q r ε cone,
    standard.Background (ε • B + Rate.filteredBanks (σ Q r J ε q)) (b q) (d q) e
  seed : ∀ s : Scalar.Band standard.H, Scalar.phaseSq s.val * BoundedHolder.value e s =
    ε * (partialWave B 0 s).im
  identifies : ∀ q ∈ region Q r ε cone, ∀ Z : standard.Data,
    Profile.Identifies (base q + U Z) (ε • B + trace (σ Q r J ε q) Z)

theorem liftSize_nonneg (hL : 0 < L) : 0 ≤ liftSize L := by unfold liftSize; positivity

theorem coreSize_nonneg (Q : Kernel) (r : ℝ) (hJ : Rate.MaskBound J) : 0 ≤ coreSize Q r J := by
  have h₀ := hJ.extensionCost_ge (Rate.bufferSize_nonneg hJ le_rfl)
  exact mul_nonneg (by linarith [Rate.bufferSize_nonneg hJ (le_refl 0)]) (by unfold ballCoeff; positivity)

theorem Trial.control (h : Trial B Q U r J L ε) (hJ : Rate.MaskBound J)
    (hq : q ∈ region Q r ε cone)
    (hZ : SmallLift standard.T W (h.b q) (h.d q) h.e (L*ε) Z) :
    Controlled (profile Q r J ε q) Z (coreSize Q r J) (liftSize L) ε := by
  have hq₀ := mem_closedBall_zero_iff.mp hq.2
  have hΛ := Rate.bufferSize_nonneg hJ (le_refl 0)
  have hs := Profile.spatial hq.1 hq₀ hJ hΛ
  rw [← mul_assoc] at hs
  have hu := Profile.reconstruct hq.1 hq₀ hJ hΛ
  refine ⟨hs,hu.delayed,hu.positive,?_⟩
  calc
    _ = ‖(h.d q + Z) - h.d q‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖h.d q + Z‖ + ‖h.d q‖ := norm_sub_le _ _
    _ ≤ Scalar.radius W (L*ε) + L * ε^2 := add_le_add hZ.1 (h.d_bound _ hq)
    _ = _ := by unfold liftSize Scalar.radius; ring

theorem Trial.defect (a : Seed A H B K c b) (h : Trial B Q U r J L ε)
    (hJ : Rate.MaskBound J) (hδ : L*ε ≤ Scalar.threshold standard.T W)
    (hq : q ∈ region Q r ε cone)
    (hZ : SmallLift standard.T W (h.b q) (h.d q) h.e (L*ε) Z)
    (s : ℝ) (hs : s ∈ Ioc (4:ℝ) (35/2)) :
    (partialWave (ε • B + trace (σ Q r J ε q) Z) 0 s).im -
      ‖partialWave (ε • B + trace (σ Q r J ε q) Z) 0 s‖^2 = ε * (partialWave B 0 s).im := by
  let z := Scalar.lift (h.b_bound q hq) h.e_bound hδ
  have hz : Z = z := by
    refine (Scalar.exists_lift (h.b_bound q hq) h.e_bound hδ).unique hZ ⟨?_,?_⟩
    · unfold z
      rw [Scalar.lift_add]
      exact (Scalar.solve_spec (h.b_bound q hq) h.e_bound hδ).1
    · exact Scalar.lift_eq _ _ _
  have hc := (h.control hJ hq hZ).spatial.analytic
  have hbase := bank_add (a.amplitude.smul ε).boundary hc.boundary
  let t : Scalar.Band standard.H := ⟨s,hs.1.le,hs.2⟩
  rw [trace,← add_assoc,hz]
  exact (standard.corrected_defect hbase (h.wave q hq) (h.b_bound q hq) h.e_bound hδ t).trans
    (h.seed t)

/-- Solve the scalar equation and the equation for all higher waves at one
coupling. The uniform estimates are required on the closed trial region.
No fixed point or invariance of its cone is assumed. -/
theorem exists_of_trials (a : Seed A H B K c b) (hQ : Profile.Realizes Q)
    (hJ : Rate.MaskBound J) (hr : 0 < r) (hL : 0 < L)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hT : ∀ ε ∈ Ioc 0 R₀, Nonempty (Trial B Q U r J L ε)) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  obtain ⟨R₁,hR₁,hphase⟩ := phase_interval a.amplitude a.input a.extension
    (fun s hs => a.strict s hs 0 ⟨0,rfl⟩) (coreSize Q r J) (liftSize L)
  let R := min R₀ (min R₁ (Scalar.Coupled.cutoff standard.T W U Q r L))
  have hR : 0 < R := lt_min hR₀ (lt_min hR₁ (cutoff_pos standard.T W U Q hr hL))
  refine exists_of_spectra a hR (coreSize_nonneg Q r hJ) (liftSize_nonneg hL) ?_
  intro ε he
  obtain ⟨he₀,he₁,hc⟩ := (show ε ≤ R₀ ∧ ε ≤ R₁ ∧ ε ≤ Scalar.Coupled.cutoff standard.T W U Q r L by
    simpa only [R,le_min_iff] using he.2)
  obtain ⟨h⟩ := hT ε ⟨he.1,he₀⟩
  have hδ : L*ε ≤ Scalar.threshold standard.T W := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (hc.trans (min_le_left _ _))
  have high (q : State) (hq : q ∈ region Q r ε cone) : UpperSigns (profile Q r J ε q) :=
    Profile.upperSigns hq.1 (mem_closedBall_zero_iff.mp hq.2) hJ (le_refl 0)
  have signs (q : State) (hq : q ∈ region Q r ε cone) (Z : standard.Data)
      (hZ : SmallLift standard.T W (h.b q) (h.d q) h.e (L*ε) Z) :=
    hphase ε ⟨he.1,he₁⟩ _ _ (h.control hJ hq hZ) (high q hq) (h.defect a hJ hδ hq hZ)
  obtain ⟨⟨q,Z⟩,⟨hq,hZ,hfix⟩,-⟩ := exists_unique_coupled standard.T W U Q cone
    Profile.isClosed_cone Profile.zero_mem_cone hr hL he.1.le hc h.e h.b h.d h.base
    h.e_bound h.b_bound h.d_bound h.base_bound h.lip
    (fun q hq Z hZ => hQ.maps (h.identifies q hq Z) (signs q hq Z hZ))
  refine ⟨profile Q r J ε q,Z,h.control hJ hq hZ,high q hq,?_,h.defect a hJ hδ hq hZ⟩
  exact hQ.fixed (Λ := Rate.bufferSize J 0) hq.1 (mem_closedBall_zero_iff.mp hq.2)
    hfix (h.identifies q hq Z) (signs q hq Z hZ)

end Froissart.Model
