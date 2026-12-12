module

public import Froissart.BoundaryWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approach filters and the symmetry of boundary values

At most two of the three channels can be on their cuts. Perturb those coordinates
independently, moving strictly above or below each open lip and towards the real
interior at an endpoint. The remaining coordinate is determined by the Mandelstam
relation. This gives a common path for all labels agreeing on open lips, even at
a double endpoint. No boundary symmetry is postulated.
-/

@[expose] public section

namespace Froissart

open Filter Set
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {A : Point → ℂ} {B B' : Bank → Point → ℂ}

@[fun_prop] theorem continuous_coordinate (j : Channel) : Continuous (coordinate j) := by
  cases j
  · exact continuous_fst
  · exact continuous_snd
  · exact (continuous_const.sub continuous_fst).sub continuous_snd

theorem isClosed_onCut : IsClosed {z : ℂ | OnCut z} :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

theorem isOpen_domain : IsOpen domain := by
  have heq : domain = ⋂ j : Channel, coordinate j ⁻¹' {z : ℂ | OnCut z}ᶜ := by
    ext p
    simp [domain]
  let : Finite Channel := Finite.of_surjective
    (![Channel.s, Channel.t, Channel.u] : Fin 3 → Channel)
    (by intro j; cases j; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩)
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isClosed_onCut.isOpen_compl.preimage
    (continuous_coordinate j)

private def shift (v : Point) : Channel → ℂ
  | .s => v.1
  | .t => v.2
  | .u => -v.1 - v.2

private theorem shift_coordinate (p v : Point) (x : ℝ) (j : Channel) :
    coordinate j (p.1 + x * v.1, p.2 + x * v.2) =
      coordinate j p + x * shift v j := by
  cases j <;> simp only [coordinate, shift]
  ring

/-- Any displacement can be realized simultaneously on the incident channels. -/
private theorem exists_shift (p : Point) (d : Channel → ℂ) :
    ∃ v : Point, ∀ j, OnCut (coordinate j p) → shift v j = d j := by
  by_cases hs : OnCut (coordinate .s p)
  · by_cases ht : OnCut (coordinate .t p)
    · refine ⟨(d .s, d .t), ?_⟩
      intro j hj
      cases j
      · rfl
      · rfl
      · have hs' := hs.2
        have ht' := ht.2
        have hu' := hj.2
        simp [coordinate] at hs' ht' hu'
        linarith
    · refine ⟨(d .s, -d .s - d .u), ?_⟩
      intro j hj
      cases j
      · rfl
      · exact (ht hj).elim
      · simp [shift]
  · refine ⟨(-d .t - d .u, d .t), ?_⟩
    intro j hj
    cases j
    · exact (hs hj).elim
    · rfl
    · simp only [shift]
      ring

private noncomputable def lipDirection (b : Bool) (z : ℂ) : ℂ :=
  if 4 < z.re then (if b then Complex.I else -Complex.I) else -1

private theorem lipDirection_spec {b b' : Bool} {z : ℂ} (hz : OnCut z)
    (hbb : 4 < z.re → b = b') {x : ℝ} (hx : 0 < x) :
    ¬ OnCut (z + x * lipDirection b z) ∧ OnSide b' (z + x * lipDirection b z) := by
  rcases hz.2.eq_or_lt with h | h
  · cases b' <;> simp [OnCut, OnSide, lipDirection, hz.1, not_lt.mpr h.ge] <;> linarith
  · rw [hbb h]
    cases b' <;> simp [OnCut, OnSide, lipDirection, hz.1, h, hx.ne', hx.le]

/-- One path approaches every bank with the specified signs on open cuts.
Signs at threshold endpoints need not be specified. -/
theorem common_approach_path (b : Bank) (p : Point) :
    ∃ f : ℝ → Point, ∀ b' : Bank,
      (∀ j, OnCut (coordinate j p) → 4 < (coordinate j p).re → b j = b' j) →
      Tendsto f (𝓝[>] 0) (𝓝[approachSet b' p] p) := by
  obtain ⟨v, hv⟩ := exists_shift p (fun j ↦ lipDirection (b j) (coordinate j p))
  let f : ℝ → Point := fun x ↦ (p.1 + x * v.1, p.2 + x * v.2)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨f, fun b' hbb ↦ tendsto_nhdsWithin_iff.mpr ⟨hf, ?_⟩⟩
  have hj (j : Channel) : ∀ᶠ x in 𝓝[>] (0 : ℝ), ¬ OnCut (coordinate j (f x)) ∧
      (OnCut (coordinate j p) → OnSide (b' j) (coordinate j (f x))) := by
    by_cases hp : OnCut (coordinate j p)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      dsimp only [f]
      rw [shift_coordinate, hv j hp]
      exact ⟨(lipDirection_spec hp (hbb j hp) hx).1, fun _ ↦
        (lipDirection_spec hp (hbb j hp) hx).2⟩
    · have ht := ((continuous_coordinate j).tendsto p).comp hf
      filter_upwards [ht (isClosed_onCut.isOpen_compl.mem_nhds hp)] with x h
      exact ⟨h, fun h' ↦ (hp h').elim⟩
  filter_upwards [hj .s, hj .t, hj .u] with x hs ht hu
  constructor
  · intro j
    cases j
    · exact hs.1
    · exact ht.1
    · exact hu.1
  · intro j
    cases j
    · exact hs.2
    · exact ht.2
    · exact hu.2

/-- The bank limit in the challenge is always taken along a nonempty filter. -/
theorem approach_neBot (b : Bank) (p : Point) : (𝓝[approachSet b p] p).NeBot := by
  obtain ⟨_, hf⟩ := common_approach_path b p
  exact (hf b (fun _ _ _ ↦ rfl)).neBot

/-- Labels and chosen extensions are irrelevant off the open cuts. -/
theorem bank_eq_of_open_lips (h : HasBankValues A B) (h' : HasBankValues A B')
    {b b' : Bank} {p : Point} (hp : p ∉ domain)
    (hbb : ∀ j, OnCut (coordinate j p) → 4 < (coordinate j p).re → b j = b' j) :
    B b p = B' b' p := by
  obtain ⟨_, hf⟩ := common_approach_path b p
  exact tendsto_nhds_unique ((h.limit b p hp).comp (hf b (fun _ _ _ ↦ rfl)))
    ((h'.limit b' p hp).comp (hf b' hbb))

/-- The analytic function determines all the boundary values used by the problem. -/
theorem bank_unique (h : HasBankValues A B) (h' : HasBankValues A B') (b : Bank)
    {p : Point} (hp : p ∉ domain) : B b p = B' b p :=
  bank_eq_of_open_lips h h' hp (fun _ _ _ ↦ rfl)

/-- Transport a bank limit through a continuous symmetry of the amplitude. -/
theorem bank_map (h : HasBankValues A B) {φ : Point → Point} {g : ℂ → ℂ}
    (hφ : Continuous φ) (hg : Continuous g) (ha : ∀ q ∈ domain, g (A q) = A (φ q))
    {p : Point} (hp : p ∉ domain) (hp' : φ p ∉ domain)
    {b b' : Bank} (hf : MapsTo φ (approachSet b p) (approachSet b' (φ p))) :
    g (B b p) = B b' (φ p) := by
  have := approach_neBot b p
  have ht : Tendsto φ (𝓝[approachSet b p] p) (𝓝[approachSet b' (φ p)] (φ p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hφ.tendsto p).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hq ↦ hf hq⟩
  have heq : (g ∘ A) =ᶠ[𝓝[approachSet b p] p] (A ∘ φ) :=
    eventually_mem_nhdsWithin.mono fun q hq ↦ ha q hq.1
  exact tendsto_nhds_unique (((hg.tendsto _).comp (h.limit b p hp)).congr' heq)
    ((h.limit b' (φ p) hp').comp ht)

/-- A permutation of the three Mandelstam coordinates permutes all bank labels. -/
theorem bank_crossing (h : HasBankValues A B) {φ : Point → Point} {σ : Channel → Channel}
    (hφ : Continuous φ) (hσ : Function.Surjective σ)
    (hcoord : ∀ j q, coordinate j (φ q) = coordinate (σ j) q)
    (hc : ∀ q ∈ domain, A q = A (φ q)) (b : Bank) {p : Point} (hp : p ∉ domain) :
    B b p = B (b ∘ σ) (φ p) := by
  refine bank_map h hφ continuous_id hc hp (fun hm ↦ hp ?_) ?_
  · intro j
    obtain ⟨k, rfl⟩ := hσ j
    simpa only [hcoord] using hm k
  · intro q hq
    constructor
    · intro j
      rw [hcoord]
      exact hq.1 _
    · intro j
      rw [hcoord, hcoord]
      exact hq.2 _

/-- The t,u transposition acts on the physical trace without a separate bank axiom. -/
theorem upperTrace_crossing (h : HasBankValues A B)
    (hc : ∀ p ∈ domain, A p = A (p.1, coordinate .u p)) {s : ℝ} (hs : 4 ≤ s) (t : ℝ) :
    upperTrace B s t = upperTrace B s (4 - s - t) := by
  let σ : Channel → Channel
    | .s => .s
    | .t => .u
    | .u => .t
  let φ : Point → Point := fun q ↦ (q.1, coordinate .u q)
  have hφ : Continuous φ := continuous_fst.prodMk (continuous_coordinate .u)
  have hσ : Function.Surjective σ := fun j ↦ ⟨σ j, by cases j <;> rfl⟩
  have hcoord (j : Channel) (p : Point) : coordinate j (φ p) = coordinate (σ j) p := by
    cases j <;> simp [φ, coordinate, σ]
  have hp : ((s : ℂ), (t : ℂ)) ∉ domain :=
    fun hm ↦ hm .s (by simpa [OnCut, coordinate] using hs)
  simpa [upperTrace, φ, coordinate, Function.comp_def] using
    bank_crossing h hφ hσ hcoord hc (fun _ ↦ true) hp

end Froissart
