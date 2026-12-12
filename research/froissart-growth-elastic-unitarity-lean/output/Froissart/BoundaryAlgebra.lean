module

public import Froissart.Boundary
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Analytic components of a crossing sum

An oriented summand need not satisfy crossing or unitarity. Its growth exponent
is kept explicit. The same analytic function supplies every limit in all sums
and products, including where two cuts meet.
-/

@[expose] public section

namespace Froissart

open Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- An analytic summand before imposing permutation symmetry and unitarity.
Allowing exponent zero includes uniformly bounded summands. -/
structure AnalyticBlock (n : ℝ) (A : Point → ℂ) (B : Bank → Point → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ A domain
  hermitian : ∀ p ∈ domain, A (star p.1, star p.2) = star (A p)
  growth : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ domain, ‖A p‖ ≤ C * (1 + ‖p.1‖ + ‖p.2‖) ^ n
  boundary : HasBankValues A B

variable {A A' : Point → ℂ} {B B' : Bank → Point → ℂ} {n m : ℝ}

/-- Any common strictly positive exponent suffices, even if it exceeds one-half. -/
theorem bank_of_compactHolder {μ : ℝ} (hμ : 0 < μ)
    (hlim : ∀ b p, p ∉ domain → Tendsto A (𝓝[approachSet b p] p) (𝓝 (B b p)))
    (hH : ∀ j b, CompactHolder μ (closedFace j b) (B b)) :
    HasBankValues A B := by
  refine ⟨hlim, min μ (1 / 2), by positivity, min_le_right _ _, ?_⟩
  exact fun j b ↦ (hH j b).mono_exp (by positivity) (min_le_left _ _)

theorem bank_add (h : HasBankValues A B) (h' : HasBankValues A' B') :
    HasBankValues (A + A') (B + B') := by
  obtain ⟨μ, hμ, _, hH⟩ := h.holder
  obtain ⟨ν, hν, _, hH'⟩ := h'.holder
  have hmin := lt_min hμ hν
  refine bank_of_compactHolder hmin (fun b p hp ↦
    (h.limit b p hp).add (h'.limit b p hp)) ?_
  intro j b
  have hf : CompactHolder μ (closedFace j b) (B b) := hH j b
  have hg : CompactHolder ν (closedFace j b) (B' b) := hH' j b
  exact (hf.mono_exp hmin.le (min_le_left _ _)).add
    (hg.mono_exp hmin.le (min_le_right _ _))

theorem bank_mul (h : HasBankValues A B) (h' : HasBankValues A' B') :
    HasBankValues (A * A') (B * B') := by
  obtain ⟨μ, hμ, _, hH⟩ := h.holder
  obtain ⟨ν, hν, _, hH'⟩ := h'.holder
  have hmin := lt_min hμ hν
  refine bank_of_compactHolder hmin (fun b p hp ↦
    (h.limit b p hp).mul (h'.limit b p hp)) ?_
  intro j b
  have hf : CompactHolder μ (closedFace j b) (B b) := hH j b
  have hg : CompactHolder ν (closedFace j b) (B' b) := hH' j b
  exact (hf.mono_exp hmin.le (min_le_left _ _)).mul
    (hg.mono_exp hmin.le (min_le_right _ _)) hmin

/-- The same polynomial envelope also bounds every incident boundary value,
with no dependence on the chosen lip. -/
theorem bank_norm_le (h : HasBankValues A B) {C : ℝ}
    (hg : ∀ p ∈ domain, ‖A p‖ ≤ C * (1 + ‖p.1‖ + ‖p.2‖) ^ n)
    (b : Bank) {p : Point} (hp : p ∉ domain) :
    ‖B b p‖ ≤ C * (1 + ‖p.1‖ + ‖p.2‖) ^ n := by
  have := approach_neBot b p
  have hc : Continuous (fun q : Point ↦ C * (1 + ‖q.1‖ + ‖q.2‖) ^ n) := by
    exact continuous_const.mul
      ((show Continuous (fun q : Point ↦ 1 + ‖q.1‖ + ‖q.2‖) by fun_prop).rpow_const
        (fun _ ↦ Or.inl (by positivity)))
  exact le_of_tendsto_of_tendsto (h.limit b p hp).norm
    ((hc.tendsto p).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun q hq ↦ hg q hq.1)

namespace AnalyticBlock

theorem mono (h : AnalyticBlock n A B) (hm : n ≤ m) : AnalyticBlock m A B := by
  refine ⟨h.holomorphic, h.hermitian, ?_, h.boundary⟩
  obtain ⟨C, hC, hbound⟩ := h.growth
  refine ⟨C, hC, fun p hp ↦ (hbound p hp).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow_of_exponent_le
    (by linarith [norm_nonneg p.1, norm_nonneg p.2]) hm

/-- Strictly positive constants for the exact growth field of Admissible. -/
theorem polynomialBound (h : AnalyticBlock n A B) :
    ∃ C n : ℝ, 0 < C ∧ 0 < n ∧ ∀ p ∈ domain,
      ‖A p‖ ≤ C * (1 + ‖p.1‖ + ‖p.2‖) ^ n := by
  obtain ⟨C, hC, hbound⟩ := (h.mono (le_max_left n 1)).growth
  refine ⟨C + 1, max n 1, by positivity, by positivity, fun p hp ↦ ?_⟩
  exact (hbound p hp).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (by positivity) _))

theorem add (h : AnalyticBlock n A B) (h' : AnalyticBlock n A' B') :
    AnalyticBlock n (A + A') (B + B') := by
  refine ⟨h.holomorphic.add h'.holomorphic, ?_, ?_, bank_add h.boundary h'.boundary⟩
  · intro p hp
    simp only [Pi.add_apply, h.hermitian p hp, h'.hermitian p hp, star_add]
  · obtain ⟨C, hC, hc⟩ := h.growth
    obtain ⟨D, hD, hd⟩ := h'.growth
    refine ⟨C + D, add_nonneg hC hD, fun p hp ↦ ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hc p hp) (hd p hp))

theorem mul (h : AnalyticBlock n A B) (h' : AnalyticBlock m A' B') :
    AnalyticBlock (n + m) (A * A') (B * B') := by
  refine ⟨h.holomorphic.mul h'.holomorphic, ?_, ?_, bank_mul h.boundary h'.boundary⟩
  · intro p hp
    simp only [Pi.mul_apply, h.hermitian p hp, h'.hermitian p hp, star_mul, mul_comm]
  · obtain ⟨C, hC, hc⟩ := h.growth
    obtain ⟨D, hD, hd⟩ := h'.growth
    refine ⟨C * D, mul_nonneg hC hD, fun p hp ↦ ?_⟩
    rw [Pi.mul_apply, norm_mul, Real.rpow_add (by positivity), mul_mul_mul_comm]
    exact mul_le_mul (hc p hp) (hd p hp) (norm_nonneg _) (by positivity)

theorem const (r : ℝ) : AnalyticBlock 0 (fun _ ↦ (r : ℂ)) (fun _ _ ↦ (r : ℂ)) := by
  refine ⟨differentiableOn_const _, ?_, ⟨‖(r : ℂ)‖, norm_nonneg _, ?_⟩, ?_⟩
  · intro _ _
    simp
  · intro _ _
    simp
  · exact bank_of_compactHolder (by norm_num : (0 : ℝ) < 1)
      (fun _ _ _ ↦ tendsto_const_nhds) (fun _ _ ↦ CompactHolder.const _)

theorem real_mul (h : AnalyticBlock n A B) (r : ℝ) :
    AnalyticBlock n (fun p ↦ (r : ℂ) * A p) (fun b p ↦ (r : ℂ) * B b p) := by
  have hr := (const r).mul h
  rw [zero_add] at hr
  exact hr

theorem smul (h : AnalyticBlock n A B) (r : ℝ) :
    AnalyticBlock n (r • A) (r • B) := by
  rw [show r • A = fun p ↦ (r : ℂ) * A p by funext; exact Complex.real_smul,
    show r • B = fun b p ↦ (r : ℂ) * B b p by funext; exact Complex.real_smul]
  exact h.real_mul r

end AnalyticBlock

end Froissart
