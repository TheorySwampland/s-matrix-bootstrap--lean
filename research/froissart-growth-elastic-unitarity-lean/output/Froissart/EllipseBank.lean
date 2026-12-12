module

public import Froissart.Boundary
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith

/-!
# Holomorphy along the bank of a fixed energy

The challenge's limit is a joint limit. Consequently convergence of displaced
slices is locally uniform in transfer off the other two cuts. At a fixed energy
the translated u-cut moves with the displacement, so differentiability of the
approximants is used only on a neighborhood of each point.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Filter Set
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

/-- The transfer plane with the t and u cuts removed, at fixed real energy. -/
def transferDomain (s : ℝ) : Set ℂ :=
  {z | ¬ OnCut z ∧ ¬ OnCut (4 - (s : ℂ) - z)}

/-- The value of one bank of the original amplitude, at complex transfer. -/
def bankSlice (B : Bank → Point → ℂ) (b : Bank) (s : ℝ) (z : ℂ) : ℂ :=
  B b (s, z)

/-- A displacement into the interior on the requested side of the s-cut. -/
def bankEnergy (b : Bank) (s u : ℝ) : ℂ :=
  s + (if b .s then (u : ℂ) else -(u : ℂ)) * I

theorem isOpen_transferDomain (s : ℝ) : IsOpen (transferDomain s) :=
  isClosed_onCut.isOpen_compl.inter
    (isClosed_onCut.isOpen_compl.preimage (continuous_const.sub continuous_id'))

@[fun_prop] theorem continuous_bankEnergy (b : Bank) (s : ℝ) : Continuous (bankEnergy b s) := by
  unfold bankEnergy
  cases b .s <;> simp <;> fun_prop

theorem bankEnergy_zero (b : Bank) (s : ℝ) : bankEnergy b s 0 = s := by
  simp [bankEnergy]

theorem bankEnergy_mem (b : Bank) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    ¬ OnCut (bankEnergy b s u) ∧ OnSide (b .s) (bankEnergy b s u) := by
  unfold bankEnergy OnCut OnSide
  cases b .s <;> simp [hu.ne', hu.le]

private theorem tendsto_bankPoint (b : Bank) (s : ℝ) (z : ℂ) :
    Tendsto (fun p : ℝ × ℂ => (bankEnergy b s p.1, p.2))
      (𝓝[>] 0 ×ˢ 𝓝 z) (𝓝 ((s : ℂ), z)) := by
  have he : Tendsto (bankEnergy b s) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    simpa only [bankEnergy_zero] using
      ((continuous_bankEnergy b s).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  exact (he.comp tendsto_fst).prodMk_nhds tendsto_snd

/-- Both uncut coordinates stay off their cuts locally in the two variables. -/
theorem eventually_bankPoint_mem (b : Bank) {s : ℝ} {z : ℂ} (hz : z ∈ transferDomain s) :
    ∀ᶠ p : ℝ × ℂ in 𝓝[>] 0 ×ˢ 𝓝 z, (bankEnergy b s p.1, p.2) ∈ domain := by
  have hp := tendsto_bankPoint b s z
  have ht := ((continuous_coordinate .t).tendsto _).comp hp
  have hu := ((continuous_coordinate .u).tendsto _).comp hp
  filter_upwards [tendsto_fst.eventually (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))),
    ht (isClosed_onCut.isOpen_compl.mem_nhds hz.1),
    hu (isClosed_onCut.isOpen_compl.mem_nhds hz.2)] with p h₀ h₁ h₂ j
  cases j
  · exact (bankEnergy_mem b s h₀).1
  · exact h₁
  · exact h₂

/-- The joint limit includes arbitrary correlated displacements in transfer. -/
theorem tendsto_bankSlice_joint (h : HasBankValues A B) (b : Bank) {s : ℝ} (hs : 4 ≤ s)
    {z : ℂ} (hz : z ∈ transferDomain s) :
    Tendsto (fun p : ℝ × ℂ => A (bankEnergy b s p.1, p.2))
      (𝓝[>] 0 ×ˢ 𝓝 z) (𝓝 (bankSlice B b s z)) := by
  have hp : ((s : ℂ), z) ∉ domain := fun hm => hm .s (by simpa [OnCut, coordinate] using hs)
  refine (h.limit b ((s : ℂ), z) hp).comp (f := fun p : ℝ × ℂ => (bankEnergy b s p.1, p.2))
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_bankPoint b s z, ?_⟩)
  filter_upwards [eventually_bankPoint_mem b hz,
    tendsto_fst.eventually (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hm h₀
  refine ⟨hm, ?_⟩
  intro j hj
  cases j
  · exact (bankEnergy_mem b s h₀).2
  · exact (hz.1 hj).elim
  · exact (hz.2 hj).elim

theorem tendsto_bankSlice (h : HasBankValues A B) (b : Bank) {s : ℝ} (hs : 4 ≤ s)
    {z : ℂ} (hz : z ∈ transferDomain s) :
    Tendsto (fun u : ℝ => A (bankEnergy b s u, z)) (𝓝[>] 0) (𝓝 (bankSlice B b s z)) :=
  (tendsto_bankSlice_joint h b hs hz).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- Local uniform convergence needs only joint bank limits. -/
theorem tendstoLocallyUniformlyOn_bankSlice (h : HasBankValues A B) (b : Bank)
    {s : ℝ} (hs : 4 ≤ s) :
    TendstoLocallyUniformlyOn (fun (u : ℝ) (w : ℂ) => A (bankEnergy b s u, w))
      (bankSlice B b s) (𝓝[>] 0) (transferDomain s) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  have hnear : {p : ℝ × ℂ | dist (A (bankEnergy b s p.1, p.2)) (bankSlice B b s z) < ε / 2}
      ∈ 𝓝[>] 0 ×ˢ 𝓝 z :=
    Metric.tendsto_nhds.mp (tendsto_bankSlice_joint h b hs hz) _ (half_pos hε)
  obtain ⟨V, hV, hnear⟩ := Filter.mem_prod_iff_right.mp hnear
  refine ⟨V ∩ transferDomain s, inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin,
    hnear.mono ?_⟩
  intro u hu w hw
  have hw' : dist (bankSlice B b s w) (bankSlice B b s z) ≤ ε / 2 := by
    apply le_of_tendsto ((tendsto_bankSlice h b hs hw.2).dist tendsto_const_nhds)
    exact hnear.mono fun v hv =>
      le_of_lt (show dist (A (bankEnergy b s v, w)) (bankSlice B b s z) < ε / 2 from hv w hw.1)
  exact (dist_triangle_right _ _ (bankSlice B b s z)).trans_lt
    ((add_lt_add_of_le_of_lt hw' (show dist (A (bankEnergy b s u, w)) (bankSlice B b s z) < ε / 2
      from hu w hw.1)).trans_eq (add_halves ε))

/-- Complex analyticity of the chosen bank on the full doubly cut transfer plane,
including the energy threshold s = 4. -/
theorem analyticOnNhd_bankSlice (h : HasBankValues A B) (ha : DifferentiableOn ℂ A domain)
    (b : Bank) {s : ℝ} (hs : 4 ≤ s) : AnalyticOnNhd ℂ (bankSlice B b s) (transferDomain s) := by
  intro z hz
  obtain ⟨V, hV, hnear⟩ := Filter.mem_prod_iff_right.mp (eventually_bankPoint_mem b hz)
  obtain ⟨W, hW, hw, hzW⟩ := mem_nhds_iff.mp (inter_mem hV ((isOpen_transferDomain s).mem_nhds hz))
  have ht := (tendstoLocallyUniformlyOn_bankSlice h b hs).mono (show W ⊆ transferDomain s from
    fun w hw => (hW hw).2)
  refine ((ht.differentiableOn ?_ hw).analyticOnNhd hw) _ hzW
  filter_upwards [hnear] with u hu
  exact ha.comp (f := fun w : ℂ => (bankEnergy b s u, w))
    (differentiableOn_const _ |>.prodMk differentiableOn_id) (fun w hw => hu w (hW hw).1)

/-- Transfer points off the two cuts, on the specified side of whichever
cut passes through z. At an endpoint the uncut real interval is allowed. -/
def transferApproach (b : Bank) (s : ℝ) (z : ℂ) : Set ℂ :=
  {w | w ∈ transferDomain s ∧ (OnCut z → OnSide (b .t) w) ∧
    (OnCut (4 - (s : ℂ) - z) → OnSide (b .u) (4 - (s : ℂ) - w))}

/-- The displacement can keep the incident transfer channel fixed even when the
approximating transfer is real. This handles tangential approaches at both thresholds. -/
private theorem exists_bank_displacement (b : Bank) {s : ℝ} (hs : 4 ≤ s)
    {z w : ℂ} (hw : w ∈ transferApproach b s z) :
    ∃ c : ℝ → ℂ, Tendsto c (𝓝[>] 0) (𝓝 w) ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, (bankEnergy b s u, c u) ∈ approachSet b (s, z) := by
  have he : Tendsto (bankEnergy b s) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    simpa only [bankEnergy_zero] using
      ((continuous_bankEnergy b s).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  by_cases hz : OnCut z
  · have hnu : ¬ OnCut (4 - (s : ℂ) - z) := by
      intro h
      have h' := h.2
      simp at h'
      linarith [hz.2]
    refine ⟨fun _ => w, tendsto_const_nhds, ?_⟩
    filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually
      (eventually_bankPoint_mem b hw.1), self_mem_nhdsWithin] with u hu h₀
    refine ⟨hu, ?_⟩
    intro j hj
    cases j
    · exact (bankEnergy_mem b s h₀).2
    · exact hw.2.1 hz
    · exact (hnu hj).elim
  · let c := fun u => w + ((s : ℂ) - bankEnergy b s u)
    have hc : Tendsto c (𝓝[>] 0) (𝓝 w) := by
      simpa only [sub_self, add_zero] using
        (tendsto_const_nhds (x := w)).add ((tendsto_const_nhds (x := (s : ℂ))).sub he)
    refine ⟨c, hc, ?_⟩
    filter_upwards [(tendsto_id.prodMk hc).eventually
      (eventually_bankPoint_mem b hw.1), self_mem_nhdsWithin] with u hu h₀
    refine ⟨hu, ?_⟩
    intro j hj
    cases j
    · exact (bankEnergy_mem b s h₀).2
    · exact (hz hj).elim
    · rw [coordinate, show 4 - bankEnergy b s u - c u = 4 - (s : ℂ) - w by dsimp [c]; ring]
      exact hw.2.2 hj

/-- The one-variable limits on both transfer cuts are the original bank values,
including at the intersections of the s-cut with the t- or u-cut. -/
theorem tendsto_bankSlice_transfer (h : HasBankValues A B) (b : Bank)
    {s : ℝ} (hs : 4 ≤ s) (z : ℂ) :
    Tendsto (bankSlice B b s) (𝓝[transferApproach b s z] z) (𝓝 (bankSlice B b s z)) := by
  have hp : ((s : ℂ), z) ∉ domain := fun hm => hm .s (by simpa [OnCut, coordinate] using hs)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hA⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h.limit b _ hp) _ (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro w hw hwz
  obtain ⟨c, hc, hm⟩ := exists_bank_displacement b hs hw
  have hprod := tendsto_id.prodMk hc
  have hx := (tendsto_bankPoint b s w).comp hprod
  have hwz' : dist ((s : ℂ), w) ((s : ℂ), z) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hwz
  have hdist := (hx.dist (tendsto_const_nhds (x := ((s : ℂ), z)))).eventually
    (gt_mem_nhds hwz')
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto (((tendsto_bankSlice_joint h b hs hw.1).comp hprod).dist tendsto_const_nhds)
  filter_upwards [hm, hdist] with u hu hd
  exact (hA hu hd).le

/-- Any continuous interior majorant also holds on each bank. -/
theorem bank_le_of_continuous_bound (h : HasBankValues A B) (b : Bank)
    {p : Point} (hp : p ∉ domain) {g : Point → ℝ} (hg : ContinuousAt g p)
    (hb : ∀ q ∈ domain, ‖A q‖ ≤ g q) : ‖B b p‖ ≤ g p := by
  have := approach_neBot b p
  exact le_of_tendsto_of_tendsto (h.limit b p hp).norm
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun q hq => hb q hq.1)

/-- The exact polynomial bound survives taking the lip limit. -/
theorem bank_poly_bound (h : HasBankValues A B) (b : Bank)
    {p : Point} (hp : p ∉ domain) {C n : ℝ}
    (hb : ∀ q ∈ domain, ‖A q‖ ≤ C * (1 + ‖q.1‖ + ‖q.2‖) ^ n) :
    ‖B b p‖ ≤ C * (1 + ‖p.1‖ + ‖p.2‖) ^ n := by
  refine bank_le_of_continuous_bound h b hp (g := fun q => C * (1 + ‖q.1‖ + ‖q.2‖) ^ n) ?_ hb
  apply ContinuousAt.const_mul
  exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity))

end Froissart
