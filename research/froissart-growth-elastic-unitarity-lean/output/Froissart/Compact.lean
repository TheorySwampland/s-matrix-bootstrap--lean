module

public import Froissart.Floor
public import Froissart.RateCompact
public import Froissart.EllipseIntegrated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The compact interval, with the onset of the asymptotic estimate already fixed

Up to 22, the signed contribution is estimated at 18, while the seed can be
weakened from its transfer 17 to 17.1. Above 22, the transfer rectangle next
to threshold suffices for every sufficiently large external degree. The rest
of the degrees are handled by compactness for the very same seed.
-/

@[expose] public section

noncomputable section

open Real Filter Set
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {p K R U S s C D L ε q c δ : ℝ} {A : Point → ℂ} {B : Trace}
  {F : ℝ → Point → ℂ} {G : ℝ → Trace}

/-- The modest inflation of the singularity of the delayed seed also absorbs
polynomial losses in the spin. -/
theorem compact_double (hs : 4 < s) (ht : s ≤ 22) :
    Rate.α s (171/10) ≤ 2 * Rate.α s (18/5) := by
  have ha := Rate.α_nonneg hs (by norm_num : (0:ℝ) ≤ 18/5)
  apply Real.cosh_strictMonoOn.le_iff_le
    (Rate.α_nonneg hs (by norm_num : (0:ℝ) ≤ 171/10))
    (show 0 ≤ 2 * Rate.α s (18/5) by positivity) |>.mp
  rw [Rate.cosh_α hs (by norm_num), cosh_two_mul, Real.sinh_sq, Rate.cosh_α hs (by norm_num)]
  have hd := sub_pos.mpr hs
  field_simp
  linarith

theorem compact_heavy (hs : 4 < s) : Rate.α s (171/10) ≤ Rate.α s 18 := by
  have hd := sub_pos.mpr hs
  rw [Rate.α, Rate.α, Real.arcosh_le_arcosh (by positivity) (by positivity)]
  gcongr; norm_num

/-- A signed error can be charged to the seed with an explicit second-order cost. -/
theorem signed_cost {z w : ℂ} {r : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hq : 0 < q) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hb : q * r ≤ z.im) (hw : ‖w‖^2 ≤ C^2 * ε^4 * r)
    (hi : -(D * ε^2 * r) ≤ w.im) :
    4 * ‖w‖^2 ≤ w.im + ((4*C^2 + D) / q) * ε^2 * z.im := by
  have hε : ε^4 ≤ ε^2 := by
    rw [show (4:ℕ) = 2 + 2 from rfl, pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ he.1.le he.2)
  calc
    _ ≤ 4 * (C^2 * ε^4 * r) := by gcongr
    _ ≤ 4 * (C^2 * ε^2 * r) := by gcongr
    _ = -(D * ε^2 * r) + ((4*C^2 + D) / q) * ε^2 * (q*r) := by field_simp; ring
    _ ≤ _ := add_le_add hi (mul_le_mul_of_nonneg_left hb (by positivity))

def SpinCost (B D : Trace) (ε L s : ℝ) (l : ℕ) : Prop :=
  4 * ‖partialWave D l s‖^2 ≤
    (partialWave D l s).im + L * ε^2 * (partialWave B l s).im

theorem SpinCost.mono {D : Trace} {l : ℕ} (h : SpinCost B D ε L s l)
    (hz : 0 ≤ (partialWave B l s).im) {L' : ℝ} (hl : L ≤ L') : SpinCost B D ε L' s l :=
  h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) hz))

/-- Direct ellipse estimate on the correction on a fixed energy interval. -/
def OnContour (D : Trace) (ε s τ K : ℝ) : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) (2 * π),
    ‖bankSlice D (fun _ => true) s (ellipseTransfer s (ellipseScale s τ) θ)‖ ≤ K * ε^2

/-- Input for the short interval containing the negative heavy contribution. -/
structure Early (B : Trace) (G : ℝ → Trace) where
  q : ℝ
  C : ℝ
  D : ℝ
  positive : 0 < q
  nonneg : 0 ≤ C
  cost : 0 ≤ D
  seed : ∀ s ∈ Ioc (35/2 : ℝ) 22, ∀ n : ℕ, Even n →
    q * exp (-(n:ℝ) * Rate.α s (171/10)) ≤ (partialWave B n s).im
  small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ Ioc (35/2 : ℝ) 22,
    OnContour (G ε) ε s (18/5) C ∧ ∀ n : ℕ, Even n →
      -(D * ε^2 * exp (-(n:ℝ) * Rate.α s 18)) ≤ (partialWave (G ε) n s).im

theorem Early.bound (h : Early B G) (hR : 0 < R)
    (hf : ∀ ε ∈ Ioc 0 R, Coupled p ε U B (F ε) (G ε)) :
    ∃ L : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ Ioc (35/2:ℝ) 22, ∀ l : ℕ, Even l →
      SpinCost B (G ε) ε L s l := by
  let H := 6 * h.C * 22 / (18/5)
  have hH : 0 ≤ H := by unfold H; have := h.nonneg; positivity
  have heR : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 R :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hR))
  refine ⟨(4*H^2+h.D) / h.q, ?_⟩
  filter_upwards [heR, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    h.small] with ε he he₁ hlow
  intro s hs l hl
  have hs₄ : 4 < s := by linarith [hs.1]
  have ha := (hf ε he).amplitude
  have hw : ‖partialWave (G ε) l s‖ ≤ H * ε^2 * exp (-(l:ℝ) * Rate.α s (18/5)) :=
    partialWave_le_ellipseCompact ha.boundary ha.holomorphic hs₄ hs.2
      (by norm_num : (0:ℝ) < 18/5) (by norm_num) h.nonneg (hlow s hs).1 l
  have hneg : -(l:ℝ) ≤ 0 := by simp
  have hd := h.cost
  refine signed_cost ⟨he.1,he₁⟩ h.positive hd (exp_pos _).le (h.seed s hs l hl) ?_ ?_
  · refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul, sq (exp _), ← exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg (sq_nonneg H) (pow_nonneg he.1.le _))
    linarith only [mul_le_mul_of_nonpos_left (compact_double hs₄ hs.2) hneg]
  · refine le_trans (neg_le_neg ?_) ((hlow s hs).2 l hl)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (compact_heavy hs₄) hneg)) (by positivity)

/-- A single seed constant for any finite collection of even partial waves. -/
theorem seed_min (ha : HasBankValues A B) (hS : 22 ≤ S)
    (hpos : ∀ s ∈ Icc 22 S, ∀ n : ℕ, Even n → 0 < (partialWave B n s).im) (N : ℕ) :
    ∃ q : ℝ, 0 < q ∧ ∀ s ∈ Icc 22 S, ∀ n : ℕ, n < N → Even n → q ≤ (partialWave B n s).im := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ N ih =>
    obtain ⟨q,hq,hmin⟩ := ih
    by_cases he : Even N
    · have hc : ContinuousOn (fun s => (partialWave B N s).im) (Icc 22 S) :=
        Complex.continuous_im.comp_continuousOn ((continuousOn_partialWave ha N).mono
          (fun s hs => mem_Ici.mpr (by linarith [hs.1])))
      obtain ⟨s₀,h₀,hb⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hS) hc
      refine ⟨min q (partialWave B N s₀).im, lt_min hq (hpos s₀ h₀ N he), ?_⟩
      intro s hs n hn hne
      rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with rfl|hlt
      · exact (min_le_right _ _).trans (isMinOn_iff.mp hb s hs)
      · exact (min_le_left _ _).trans (hmin s hs n hlt hne)
    · refine ⟨q,hq,?_⟩
      intro s hs n hn hne
      have hne' : n ≠ N := fun h => he (h ▸ hne)
      exact hmin s hs n (by omega) hne

/-- The late compact band uses only strict seed positivity at fixed spin,
a compact bound before angular projection, and the real threshold reserve. -/
structure Late (B : Trace) (G : ℝ → Trace) where
  c : ℝ
  δ : ℝ
  pos : 0 < c
  width : 0 < δ
  narrow : δ ≤ 1/100
  seed : ∀ s : ℝ, 22 ≤ s → ∀ n : ℕ, Even n → 0 < (partialWave B n s).im
  real : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (15:ℝ) (31/2), ∀ t ∈ thresholdCell δ,
    c * ε^2 * √(t-4) ≤ (transferJump (ε • B + G ε) x t).re
  contour : ∀ S : ℝ, 22 ≤ S → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ Icc 22 S, OnContour (G ε) ε s Rate.compactContour C

theorem Late.bound (h : Late B G) (hR : 0 < R) (hS : 22 ≤ S)
    (hp : 0 ≤ p) (hp' : p < 2) (ha : Amplitude p A B)
    (hf : ∀ ε ∈ Ioc 0 R, Coupled p ε U B (F ε) (G ε)) :
    ∃ L : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (22:ℝ) S, ∀ l : ℕ, Even l →
      SpinCost B (G ε) ε L s l := by
  have hS₀ : 0 < S := by linarith
  have heR : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 R :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hR))
  obtain ⟨C,hC,hc⟩ := h.contour S hS
  let H := 6 * C * S / Rate.compactContour
  have ht : 0 < Rate.compactContour := by norm_num [Rate.compactContour]
  have hH : 0 ≤ H := by unfold H; positivity
  let m := h.c ^ 2 * h.δ ^ 3 / (14 * π * S)
  have hm : 0 < m := by
    have := h.pos
    have := h.width
    unfold m
    positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (Rate.κ * log S + U)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Rate.compact_quarter hS N H hm)
  obtain ⟨q,hq,hmin⟩ := seed_min ha.boundary hS (fun s hs => h.seed s hs.1) L
  let Z := (4 * H^2 + H) / q
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine ⟨Z, ?_⟩
  filter_upwards [heR, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    hc, h.real] with ε he he₁ hco hreal
  intro s hs l hl
  have hs₄ : 4 < s := by linarith [hs.1]
  have heps := hf ε he
  have had := heps.amplitude
  have hu : ‖partialWave (G ε) l s‖ ≤ H * ε^2 * exp (-(l : ℝ) * Rate.α s Rate.compactContour) :=
    partialWave_le_ellipseCompact had.boundary had.holomorphic hs₄ hs.2 ht
      (by norm_num [Rate.compactContour]) hC (hco s hs) l
  rcases lt_or_ge l L with hsmall|hlarge
  · have hh : ‖partialWave (G ε) l s‖ ≤ H * ε^2 := hu.trans
      (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by simp) (Rate.α_nonneg hs₄ ht.le))))
    refine signed_cost (q := q) (C := H) (D := H) (r := 1)
      ⟨he.1,he₁⟩ hq hH zero_le_one ?_ ?_ ?_
    · simpa using hmin s hs l hsmall hl
    · simpa only [mul_pow, ← pow_mul, mul_one] using pow_le_pow_left₀ (norm_nonneg _) hh 2
    · rw [mul_one]
      exact (neg_le_neg ((Complex.abs_im_le_norm _).trans hh)).trans (neg_abs_le _)
  · obtain ⟨r⟩ := heps.rows s hs.1
    have hn : r.n + 1 ≤ N := by
      have hlog := Real.log_le_log (by linarith [hs.1] : 0 < s) hs.2
      have hh := (r.degree.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left hlog (by norm_num [Rate.κ] : 0 ≤ Rate.κ)) U)).trans hN.le
      exact_mod_cast hh
    have hfl (x : ℝ) (hx : x ∈ Icc (15:ℝ) (31/2)) : m * ε^4 ≤ r.σ x := by
      have hx' : x ∈ Ioc (4:ℝ) 17 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [r.light x hx']
      exact compact_floor ((ha.smul ε).add had).toAnalyticBlock had.boundary hp hp' hx
        h.width h.narrow h.pos.le (heps.low.identify hx') (heps.phase x hx') (hreal x hx) hs
    have hh := hL l hlarge hl s hs ε r.n hn r.θ r.mixing r.σ r.regular r.nonneg hfl
      _ _ had.boundary r.value hu
    exact le_trans (by linarith only [hh] : 4 * ‖partialWave (G ε) l s‖^2 ≤
      (partialWave (G ε) l s).im)
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hZ (sq_nonneg _)) (h.seed s hs.1 l hl).le))

theorem compact_of_bands (h₁ : Early B G) (h₂ : Late B G)
    (hR : 0 < R) (hp : 0 ≤ p) (hp' : p < 2) (ha : Amplitude p A B)
    (hseed : SeedInput B K)
    (hf : ∀ ε ∈ Ioc 0 R, Coupled p ε U B (F ε) (G ε)) :
    CompactInput B G := by
  intro S hS
  obtain ⟨L₁,hL₁⟩ := h₁.bound hR hf
  obtain ⟨L₂,hL₂⟩ := h₂.bound hR hS hp hp' ha hf
  refine ⟨max L₁ L₂, ?_⟩
  filter_upwards [hL₁,hL₂] with ε h₁' h₂'
  intro s hs l hl
  have hz := hseed.positive s (by linarith [hs.1]) l hl
  rcases le_total s 22 with h|h
  · exact (h₁' s ⟨hs.1,h⟩ l hl).mono hz (le_max_left _ _)
  · exact (h₂' s ⟨h,hs.2⟩ l hl).mono hz (le_max_right _ _)

/-- The corrected traces use one coupling on all real energies and for all
natural degrees. All analytic and spectral construction hypotheses are explicit. -/
theorem exists_of_bands {M cB : ℝ} (hp : 0 ≤ p) (hp' : p < 2) (hR : 0 < R)
    (ha : Amplitude p A B) (hseed : SeedInput B K) (hc : 0 < cB)
    (hl : Tendsto (fun s => crossSection B s / (log s)^2) atTop (𝓝 cB))
    (hf : ∀ ε ∈ Ioc 0 R, Coupled p ε U B (F ε) (G ε))
    (h₁ : Early B G) (h₂ : Late B G)
    (hreal : ∀ᶠ t : ℝ in atTop, ∀ ε ∈ Ioc 0 R, ∀ x ∈ Icc (81/20:ℝ) Rate.b,
      ε * (upperTrace B t 0).im ≤ (transferJump (ε • B + G ε) x t).re)
    (hm : ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Ioc 0 R, contourMass (G ε) s (ellipseScale s Rate.τ) ≤
      C * ε^2 * log s ^ M * s ^ Rate.p Rate.τ) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper :=
  exists_of_filtered hp hp' hR ha hseed hc hl hf
    (compact_of_bands h₁ h₂ hR hp hp' ha hseed hf) hreal hm

end Froissart
