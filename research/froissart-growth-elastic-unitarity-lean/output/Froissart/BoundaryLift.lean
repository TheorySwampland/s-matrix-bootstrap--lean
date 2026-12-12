module

public import Froissart.BoundaryAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-channel analytic data and crossing sums

For an incident coordinate the approach filter fixes a side. Other coordinates
can cross the real axis and the chart must agree with the holomorphic function
at every point off the cut. The estimates are local on each closed half-plane.
-/

@[expose] public section

namespace Froissart

open Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {F : ℂ → ℂ} {G : Bool → ℂ → ℂ} {n : ℝ}

@[fun_prop] theorem differentiable_coordinate (j : Channel) :
    Differentiable ℂ (coordinate j) := by
  cases j
  · exact differentiable_fst
  · exact differentiable_snd
  · exact ((differentiable_const _).sub differentiable_fst).sub differentiable_snd

theorem coordinate_star (j : Channel) (p : Point) :
    coordinate j (star p.1, star p.2) = star (coordinate j p) := by
  cases j <;> simp [coordinate]

theorem dist_coordinate_le (j : Channel) (p q : Point) :
    dist (coordinate j p) (coordinate j q) ≤ 2 * dist p q := by
  have hs : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have ht : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [two_mul]
  cases j
  · exact hs.trans (le_add_of_nonneg_right dist_nonneg)
  · exact ht.trans (le_add_of_nonneg_left dist_nonneg)
  · simp only [coordinate]
    have hb := dist_sub_sub_le (4 - p.1) p.2 (4 - q.1) q.2
    rw [dist_sub_left] at hb
    exact hb.trans (add_le_add hs ht)

theorem norm_coordinate_le (j : Channel) (p : Point) :
    ‖coordinate j p‖ ≤ 4 + ‖p.1‖ + ‖p.2‖ := by
  cases j
  · simp only [coordinate]
    linarith [norm_nonneg p.2]
  · simp only [coordinate]
    linarith [norm_nonneg p.1]
  · simp only [coordinate]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    simpa using norm_sub_le (4 : ℂ) p.1

/-- A function on the slit plane with two compatible charts including the endpoint. -/
structure SlitBlock (n : ℝ) (F : ℂ → ℂ) (G : Bool → ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F {z | ¬ OnCut z}
  hermitian : ∀ z, ¬ OnCut z → F (star z) = star (F z)
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ¬ OnCut z → ‖F z‖ ≤ C * (1 + ‖z‖) ^ n
  agree : ∀ b z, ¬ OnCut z → G b z = F z
  holder : ∃ μ : ℝ, 0 < μ ∧ ∀ b, CompactHolder μ {z | OnSide b z} (G b)

namespace SlitBlock

/-- The limit works even when the selected coordinate is off its cut at
an intersection of the other two cuts. -/
theorem limit (h : SlitBlock n F G) (j : Channel) (b : Bank) (p : Point) :
    Tendsto (F ∘ coordinate j) (𝓝[approachSet b p] p) (𝓝 (G (b j) (coordinate j p))) := by
  have ht := ((continuous_coordinate j).tendsto p).mono_left
    (nhdsWithin_le_nhds (s := approachSet b p))
  by_cases hc : OnCut (coordinate j p)
  · obtain ⟨μ, hμ, hH⟩ := h.holder
    have hs : OnSide (b j) (coordinate j p) := by
      cases hbj : b j <;> simp [OnSide, hc.1]
    have ht' : Tendsto (coordinate j) (𝓝[approachSet b p] p)
        (𝓝[{z | OnSide (b j) z}] (coordinate j p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, eventually_mem_nhdsWithin.mono fun _ hq ↦ hq.2 j hc⟩
    refine (((hH (b j)).continuousOn hμ _ hs).tendsto.comp ht').congr' ?_
    exact eventually_mem_nhdsWithin.mono fun q hq ↦ h.agree _ _ (hq.1 j)
  · rw [h.agree _ _ hc]
    exact (h.holomorphic.continuousOn _ hc).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, eventually_mem_nhdsWithin.mono fun _ hq ↦ hq.1 j⟩)

/-- Pull back a single slit to any one of the three Mandelstam variables. -/
theorem channel (h : SlitBlock n F G) (hn : 0 ≤ n) (j : Channel) :
    AnalyticBlock n (F ∘ coordinate j) (fun b ↦ G (b j) ∘ coordinate j) := by
  refine ⟨h.holomorphic.comp (differentiable_coordinate j).differentiableOn
    (fun _ hp ↦ hp j), ?_, ?_, ?_⟩
  · intro p hp
    simp only [Function.comp_apply, coordinate_star, h.hermitian _ (hp j)]
  · obtain ⟨C, hC, hc⟩ := h.growth
    refine ⟨C * (5 : ℝ) ^ n, by positivity, fun p hp ↦ ?_⟩
    refine (hc _ (hp j)).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow (by positivity) _ hn
    linarith [norm_coordinate_le j p, norm_nonneg p.1, norm_nonneg p.2]
  · obtain ⟨μ, hμ, hH⟩ := h.holder
    refine bank_of_compactHolder hμ (fun b p _ ↦ h.limit j b p) ?_
    intro k b
    exact (hH (b j)).comp hμ.le (continuous_coordinate j)
      (fun _ hx ↦ hx.2 j) (by norm_num : (0 : ℝ) ≤ 2) (dist_coordinate_le j)

end SlitBlock

/-- The crossing lift of a compact single-spectrum term. -/
def channelSum (F : ℂ → ℂ) (p : Point) : ℂ :=
  F p.1 + F p.2 + F (coordinate .u p)

/-- Its three independent signed limits. -/
def channelBanks (G : Bool → ℂ → ℂ) (b : Bank) (p : Point) : ℂ :=
  G (b .s) p.1 + G (b .t) p.2 + G (b .u) (coordinate .u p)

theorem channelSum_crossing (F : ℂ → ℂ) (p : Point) :
    channelSum F p = channelSum F (p.2, p.1) ∧
    channelSum F p = channelSum F (p.1, coordinate .u p) := by
  simp only [channelSum, coordinate, show 4 - p.2 - p.1 = 4 - p.1 - p.2 by ring,
    sub_sub_cancel]
  constructor <;> ring

theorem SlitBlock.channelSumBlock (h : SlitBlock n F G) (hn : 0 ≤ n) :
    AnalyticBlock n (channelSum F) (channelBanks G) :=
  ((h.channel hn .s).add (h.channel hn .t)).add (h.channel hn .u)

/-- Convenient form for a uniformly bounded Cauchy transform. -/
theorem channelSum_of_bounded {μ C M : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hhol : DifferentiableOn ℂ F {z | ¬ OnCut z})
    (hher : ∀ z, ¬ OnCut z → F (star z) = star (F z))
    (hbound : ∀ z, ¬ OnCut z → ‖F z‖ ≤ M)
    (hoff : ∀ b z, ¬ OnCut z → G b z = F z)
    (hhold : ∀ b z, OnSide b z → ∀ w, OnSide b w → dist (G b z) (G b w) ≤ C * dist z w ^ μ) :
    AnalyticBlock 0 (channelSum F) (channelBanks G) := by
  refine SlitBlock.channelSumBlock ⟨hhol, hher, ⟨M, hM, ?_⟩, hoff, μ, hμ,
    fun b ↦ CompactHolder.of_bound hC (hhold b)⟩ le_rfl
  intro z hz
  simpa using hbound z hz

/-- For the equal-mass physical triangle the other two terms are off cut. -/
theorem upperTrace_channelBanks (hoff : ∀ b z, ¬ OnCut z → G b z = F z)
    {s t : ℝ} (_hs : 4 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    upperTrace (channelBanks G) s t = G true s + F t + F ((4 - s - t : ℝ) : ℂ) := by
  have ht' : ¬ OnCut (t : ℂ) := by simp [OnCut]; linarith [ht.2]
  have hu' : ¬ OnCut ((4 - s - t : ℝ) : ℂ) := by simp [OnCut]; linarith [ht.1]
  simp only [upperTrace, channelBanks, coordinate, hoff _ _ ht']
  rw [show (4 : ℂ) - s - t = ((4 - s - t : ℝ) : ℂ) by push_cast; rfl, hoff _ _ hu']

theorem real_offCut (hher : ∀ z, ¬ OnCut z → F (star z) = star (F z))
    {x : ℝ} (hx : x < 4) : (F x).im = 0 := by
  have h := congrArg Complex.im (hher x (by simp [OnCut, hx]))
  simp at h
  linarith

/-- The absorptive part is independent of the physical scattering angle. -/
theorem upperTrace_channelBanks_im (hoff : ∀ b z, ¬ OnCut z → G b z = F z)
    (hher : ∀ z, ¬ OnCut z → F (star z) = star (F z))
    {s t : ℝ} (hs : 4 ≤ s) (ht : t ∈ Icc (4 - s) 0) :
    (upperTrace (channelBanks G) s t).im = (G true s).im := by
  rw [upperTrace_channelBanks hoff hs ht, Complex.add_im, Complex.add_im,
    real_offCut hher (show t < 4 by linarith [ht.2]),
    real_offCut hher (show 4 - s - t < 4 by linarith [ht.1]), add_zero, add_zero]

/-- Flipping just the s label produces a jump independent of both other labels.
Taking any second, distinct discontinuity therefore gives zero. -/
theorem channelBanks_jump_s (G : Bool → ℂ → ℂ) {b b' : Bank}
    (ht : b .t = b' .t) (hu : b .u = b' .u) (p : Point) :
    channelBanks G b p - channelBanks G b' p = G (b .s) p.1 - G (b' .s) p.1 := by
  simp [channelBanks, ht, hu]

/-- Crossing background G in the delayed seed. -/
def channelProduct (F : ℂ → ℂ) (p : Point) : ℂ :=
  F p.1 * F p.2 + F p.2 * F (coordinate .u p) + F (coordinate .u p) * F p.1

def channelProductBanks (G : Bool → ℂ → ℂ) (b : Bank) (p : Point) : ℂ :=
  G (b .s) p.1 * G (b .t) p.2 +
  G (b .t) p.2 * G (b .u) (coordinate .u p) +
  G (b .u) (coordinate .u p) * G (b .s) p.1

theorem channelProduct_crossing (F : ℂ → ℂ) (p : Point) :
    channelProduct F p = channelProduct F (p.2, p.1) ∧
    channelProduct F p = channelProduct F (p.1, coordinate .u p) := by
  simp only [channelProduct, coordinate, show 4 - p.2 - p.1 = 4 - p.1 - p.2 by ring,
    sub_sub_cancel]
  constructor <;> ring

theorem SlitBlock.channelProductBlock (h : SlitBlock n F G) (hn : 0 ≤ n) :
    AnalyticBlock (n + n) (channelProduct F) (channelProductBanks G) := by
  have hs := h.channel hn .s
  have ht := h.channel hn .t
  have hu := h.channel hn .u
  exact ((hs.mul ht).add (ht.mul hu)).add (hu.mul hs)

end Froissart
