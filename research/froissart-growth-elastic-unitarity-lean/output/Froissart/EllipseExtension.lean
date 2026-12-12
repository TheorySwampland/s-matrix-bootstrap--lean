module

public import Froissart.EllipseBank
public import Froissart.BoundaryPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extending a bank through an artificial transfer cut

Let G agree with A on the overlap of the original domain and the upper
energy tube Im s > 0, Re t < T, Re u < T. Holomorphy of G in that tube
and the original joint bank limits suffice. In particular, the labels of
the artificial transfer cuts are immaterial even at a crossing point.
Local bounds are consequences of the joint limits.

The auxiliary function G may have different values from A away from the
overlap. Its boundary values below are proved to be the original B.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Filter Set
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {A G : Point → ℂ} {B : Bank → Point → ℂ} {T s : ℝ} {z : ℂ}

/-- The common Mandelstam domain with all three thresholds displaced to T. -/
def delayedDomain (T : ℝ) : Set Point :=
  {p | ∀ j, ¬ ((coordinate j p).im = 0 ∧ T ≤ (coordinate j p).re)}

/-- At fixed real energy, both transfer real parts are below T. -/
def transferStrip (s T : ℝ) : Set ℂ :=
  {z | z.re < T ∧ (4 - (s : ℂ) - z).re < T}

/-- A sufficient open region for the common continuation of the seed. -/
def upperStrip (T : ℝ) : Set Point :=
  {p | 0 < p.1.im ∧ p.2.re < T ∧ (4 - p.1 - p.2).re < T}

theorem isOpen_transferStrip (s T : ℝ) : IsOpen (transferStrip s T) :=
  (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt (continuous_re.comp (continuous_const.sub continuous_id')) continuous_const)

theorem isOpen_upperStrip (T : ℝ) : IsOpen (upperStrip T) :=
  (isOpen_lt continuous_const (continuous_im.comp continuous_fst)).inter
    ((isOpen_lt (continuous_re.comp continuous_snd) continuous_const).inter
      (isOpen_lt (continuous_re.comp ((continuous_const.sub continuous_fst).sub continuous_snd))
        continuous_const))

theorem domain_subset_delayed (hT : 4 ≤ T) : domain ⊆ delayedDomain T := by
  intro p hp j hj
  exact hp j ⟨hj.1, hT.trans hj.2⟩

theorem upperStrip_subset_delayed (T : ℝ) : upperStrip T ⊆ delayedDomain T := by
  intro p hp j hj
  cases j
  · exact hp.1.ne' hj.1
  · exact hp.2.1.not_ge hj.2
  · exact hp.2.2.not_ge hj.2

/-- Only overlap agreement is imposed, so arbitrary totalizations outside
the two open sets have no effect. -/
structure UpperExtension (T : ℝ) (A G : Point → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ G (upperStrip T)
  agree : ∀ p ∈ domain, p ∈ upperStrip T → G p = A p

theorem UpperExtension.of_delayed (hg : DifferentiableOn ℂ G (delayedDomain T))
    (he : ∀ p ∈ domain, G p = A p) : UpperExtension T A G :=
  ⟨hg.mono (upperStrip_subset_delayed T), fun p hp _ => he p hp⟩

theorem UpperExtension.of_same (hg : DifferentiableOn ℂ A (delayedDomain T)) :
    UpperExtension T A A :=
  .of_delayed hg (fun _ _ => rfl)

/-- A closed side is a neighborhood of each of its nonreal points. -/
private theorem side_near_nonreal {b : Bool} {w : ℂ} (h : OnSide b w) (hn : w.im ≠ 0) :
    ∀ᶠ v in 𝓝 w, OnSide b v := by
  cases b
  · have hs : w.im < 0 := lt_of_le_of_ne h hn
    exact ((continuous_im.tendsto w).eventually (gt_mem_nhds hs)).mono
      fun v hv => (show v.im ≤ 0 from le_of_lt hv)
  · have hs : 0 < w.im := lt_of_le_of_ne h hn.symm
    exact ((continuous_im.tendsto w).eventually (lt_mem_nhds hs)).mono
      fun v hv => (show 0 ≤ v.im from le_of_lt hv)

/-- An excluded point with Im s positive can have only one real coordinate,
and that coordinate lies on the original transfer cut. -/
private theorem onCut_of_real_above {q : Point} (hs : 0 < q.1.im) (hq : q ∉ domain)
    (j : Channel) (hj : (coordinate j q).im = 0) : OnCut (coordinate j q) := by
  have hd : OnCut q.2 ∨ OnCut (4 - q.1 - q.2) := by
    by_contra! h
    apply hq
    intro k
    cases k
    · exact fun hk => hs.ne' hk.1
    · exact h.1
    · exact h.2
  have hu : (4 - q.1 - q.2).im = -q.1.im - q.2.im := by simp
  cases j with
  | s => exact (hs.ne' hj).elim
  | t =>
    change q.2.im = 0 at hj
    rcases hd with ht|ht
    · exact ht
    · exact False.elim (by linarith only [hs, hj, hu, ht.1])
  | u =>
    change (4 - q.1 - q.2).im = 0 at hj
    rcases hd with ht|ht
    · exact False.elim (by linarith only [hs, hj, hu, ht.1])
    · exact ht

/-- Closure of the original approach set inside the upper energy half-space
is characterized by just the original incident signs. -/
theorem mem_closure_approachSet_above {p q : Point} {b : Bank} (hs : 0 < q.1.im)
    (hside : ∀ j, OnCut (coordinate j p) → OnSide (b j) (coordinate j q)) :
    q ∈ closure (approachSet b p) := by
  by_cases hq : q ∈ domain
  · exact subset_closure ⟨hq, hside⟩
  have := approach_neBot b q
  have hv (j : Channel) : ∀ᶠ x in 𝓝[approachSet b q] q,
      OnCut (coordinate j p) → OnSide (b j) (coordinate j x) := by
    by_cases hp : OnCut (coordinate j p)
    · by_cases hj : OnCut (coordinate j q)
      · exact eventually_mem_nhdsWithin.mono fun _ hx _ => hx.2 j hj
      have hn : (coordinate j q).im ≠ 0 := fun he => hj (onCut_of_real_above hs hq j he)
      have ht := ((continuous_coordinate j).tendsto q).eventually (side_near_nonreal (hside j hp) hn)
      exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hj => (hp hj).elim
  refine mem_closure_of_tendsto
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := approachSet b q))) ?_
  filter_upwards [self_mem_nhdsWithin, hv .s, hv .t, hv .u] with x hx h₁ h₂ h₃
  refine ⟨hx.1, ?_⟩
  intro j
  cases j
  · exact h₁
  · exact h₂
  · exact h₃

namespace UpperExtension

/-- First pass the limit to points of the extended interior lying in the
closure of one of the original approach sets. -/
theorem closure_limit (g : UpperExtension T A G) (h : HasBankValues A B)
    (b : Bank) {p : Point} (hp : p ∉ domain) :
    Tendsto G (𝓝[upperStrip T ∩ closure (approachSet b p)] p) (𝓝 (B b p)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hA⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h.limit b p hp) _ (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro q hq hdist
  have := mem_closure_iff_nhdsWithin_neBot.mp hq.2
  have hU := (isOpen_upperStrip T).mem_nhds hq.1
  have hc : Tendsto G (𝓝[approachSet b p] q) (𝓝 (G q)) :=
    ((g.holomorphic.continuousOn q hq.1).continuousAt hU).tendsto.mono_left nhdsWithin_le_nhds
  have hB : Metric.ball p δ ∈ 𝓝 q := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hdist)
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine le_of_tendsto (hc.dist tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU,
    mem_nhdsWithin_of_mem_nhds hB] with r hr hrU hrB
  rw [g.agree r hr.1 hrU]
  exact (hA hr (Metric.mem_ball.mp hrB)).le

/-- The same vertical displacement works for all transfer labels. -/
def raisedEnergy (s η : ℝ) : ℂ := (s : ℂ) + (η : ℂ) * I

@[simp] theorem raisedEnergy_re (s η : ℝ) : (raisedEnergy s η).re = s := by
  simp [raisedEnergy]

@[simp] theorem raisedEnergy_im (s η : ℝ) : (raisedEnergy s η).im = η := by
  simp [raisedEnergy]

theorem raised_mem {η : ℝ} (hη : 0 < η) (hz : z ∈ transferStrip s T) :
    (raisedEnergy s η, z) ∈ upperStrip T := by
  have hu := hz.2
  simp only [sub_re, ofReal_re] at hu
  exact ⟨by simpa using hη, hz.1, by simpa only [sub_re, raisedEnergy_re] using hu⟩

/-- Fix t when its real part is at least four. In the other case fix u by
moving t in the opposite direction. The energy is the same in both paths. -/
private def anchor (s : ℝ) (z : ℂ) (η : ℝ) : Point :=
  (raisedEnergy s η, if 4 ≤ z.re then z else z - (η : ℂ) * I)

private theorem anchor_tendsto (s : ℝ) (z : ℂ) :
    Tendsto (anchor s z) (𝓝[>] 0) (𝓝 ((s : ℂ), z)) := by
  have hc : Continuous (anchor s z) := by
    unfold anchor raisedEnergy
    by_cases hz : 4 ≤ z.re
    · simp only [if_pos hz]
      fun_prop
    · simp only [if_neg hz]
      fun_prop
  simpa [anchor, raisedEnergy] using
    (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private theorem anchor_mem {η : ℝ} (hη : 0 < η) (hz : z ∈ transferStrip s T) :
    anchor s z η ∈ upperStrip T := by
  have ht := hz.1
  have hu : 4 - s - z.re < T := by simpa using hz.2
  by_cases h : 4 ≤ z.re <;>
    simpa [anchor, upperStrip, h] using And.intro hη (And.intro ht hu)

private theorem anchor_side (hs : 4 ≤ s) {η : ℝ} (hη : 0 < η)
    {b : Bank} (hb : b .s = true) (z : ℂ) (j : Channel) (hj : OnCut (coordinate j (s, z))) :
    OnSide (b j) (coordinate j (anchor s z η)) := by
  cases j with
  | s => simpa [coordinate, anchor, OnSide, hb] using hη.le
  | t =>
    change OnCut z at hj
    simp [coordinate, anchor, if_pos hj.2, OnSide, hj.1, hj.2]
  | u =>
    have hlt : ¬4 ≤ z.re := by
      have hu : 4 ≤ 4 - s - z.re := by simpa [coordinate] using hj.2
      linarith
    have he : coordinate .u (anchor s z η) = coordinate .u (s, z) := by
      simp only [coordinate, anchor, if_neg hlt, raisedEnergy]
      ring
    rw [he]
    simp [OnSide, hj.1]

private theorem anchor_limit (g : UpperExtension T A G) (h : HasBankValues A B)
    (hs : 4 ≤ s) (hz : z ∈ transferStrip s T) {b : Bank} (hb : b .s = true) :
    Tendsto (G ∘ anchor s z) (𝓝[>] 0) (𝓝 (bankSlice B b s z)) := by
  have hp : ((s : ℂ), z) ∉ domain := fun hm => hm .s (by simpa [OnCut, coordinate] using hs)
  refine (g.closure_limit h b hp).comp (tendsto_nhdsWithin_iff.mpr ⟨anchor_tendsto s z, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hm := anchor_mem hη hz
  exact ⟨hm, mem_closure_approachSet_above hm.1 (anchor_side hs hη hb z)⟩

/-- Artificial crossed lips agree for the same upper energy, even at an
intersection of the original s cut and one of the transfer cuts. -/
theorem bank_eq (g : UpperExtension T A G) (h : HasBankValues A B)
    (hs : 4 ≤ s) (hz : z ∈ transferStrip s T) {b : Bank} (hb : b .s = true) :
    bankSlice B b s z = bankSlice B (fun _ => true) s z :=
  tendsto_nhds_unique (g.anchor_limit h hs hz hb)
    (g.anchor_limit h hs hz (b := fun _ => true) rfl)

/-- Joint limit along the full upper half of the enlarged domain, including
paths traversing the original t or u cut arbitrarily often. -/
theorem limit (g : UpperExtension T A G) (h : HasBankValues A B)
    (hs : 4 ≤ s) (hz : z ∈ transferStrip s T) :
    Tendsto G (𝓝[upperStrip T] ((s : ℂ), z)) (𝓝 (bankSlice B (fun _ => true) s z)) := by
  let p : Point := (s, z)
  have hp : p ∉ domain := fun hm => hm .s (by simpa [p, OnCut, coordinate] using hs)
  let chart (i : Bool × Bool) := upperStrip T ∩ closure (approachSet (bankSigns true i.1 i.2) p)
  have ht : Tendsto G (𝓝[⋃ i, chart i] p) (𝓝 (bankSlice B (fun _ => true) s z)) := by
    rw [nhdsWithin_iUnion, tendsto_iSup]
    intro i
    rw [← g.bank_eq h hs hz (b := bankSigns true i.1 i.2) rfl]
    exact g.closure_limit h _ hp
  refine ht.mono_left (nhdsWithin_mono p ?_)
  intro q hq
  refine mem_iUnion.mpr ⟨(chartSign true q.2, chartSign true (4 - q.1 - q.2)), hq,
    mem_closure_approachSet_above hq.1 ?_⟩
  intro j _
  cases j
  · exact hq.1.le
  · exact onSide_chartSign _ _
  · exact onSide_chartSign _ _

/-- The local neighborhood bound is obtained from a unit ball at the bank
value. No growth estimate near an artificial cut is required. -/
theorem local_bound (g : UpperExtension T A G) (h : HasBankValues A B)
    (hs : 4 ≤ s) (hz : z ∈ transferStrip s T) :
    ∃ δ > 0, ∀ q ∈ upperStrip T, dist q ((s : ℂ), z) < δ →
      ‖G q‖ ≤ ‖bankSlice B (fun _ => true) s z‖ + 1 := by
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp (g.limit h hs hz) 1 zero_lt_one
  refine ⟨δ, hδ, fun q hq hδq => ?_⟩
  have hd := hb hq hδq
  rw [dist_eq_norm] at hd
  linarith only [hd, norm_sub_norm_le (G q) (bankSlice B (fun _ => true) s z)]

/-- Joint limit in the displacement and complex transfer. -/
theorem joint (g : UpperExtension T A G) (h : HasBankValues A B)
    (hs : 4 ≤ s) (hz : z ∈ transferStrip s T) :
    Tendsto (fun p : ℝ × ℂ => G (raisedEnergy s p.1, p.2))
      (𝓝[>] 0 ×ˢ 𝓝 z) (𝓝 (bankSlice B (fun _ => true) s z)) := by
  have he : Tendsto (raisedEnergy s) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    have hc : Continuous (raisedEnergy s) := by unfold raisedEnergy; fun_prop
    simpa [raisedEnergy] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine (g.limit h hs hz).comp (f := fun p : ℝ × ℂ => (raisedEnergy s p.1, p.2))
    (tendsto_nhdsWithin_iff.mpr ⟨(he.comp tendsto_fst).prodMk_nhds tendsto_snd, ?_⟩)
  filter_upwards [tendsto_fst.eventually (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))),
    tendsto_snd ((isOpen_transferStrip s T).mem_nhds hz)] with p hη hw
  exact raised_mem hη hw

theorem pointwise (g : UpperExtension T A G) (h : HasBankValues A B)
    (hs : 4 ≤ s) (hz : z ∈ transferStrip s T) :
    Tendsto (fun η : ℝ => G (raisedEnergy s η, z)) (𝓝[>] 0)
      (𝓝 (bankSlice B (fun _ => true) s z)) :=
  (g.joint h hs hz).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- Uniformity on a neighborhood follows from the joint limit and the limit
at every nearby transfer. No compact normal-family hypothesis is used. -/
theorem locally_uniform (g : UpperExtension T A G) (h : HasBankValues A B) (hs : 4 ≤ s) :
    TendstoLocallyUniformlyOn (fun (η : ℝ) (w : ℂ) => G (raisedEnergy s η, w))
      (bankSlice B (fun _ => true) s) (𝓝[>] 0) (transferStrip s T) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  let f := bankSlice B (fun _ => true) s
  have hnear : {p : ℝ × ℂ | dist (G (raisedEnergy s p.1, p.2)) (f z) < ε / 2}
      ∈ 𝓝[>] 0 ×ˢ 𝓝 z :=
    Metric.tendsto_nhds.mp (g.joint h hs hz) _ (half_pos hε)
  obtain ⟨V, hV, hnear⟩ := Filter.mem_prod_iff_right.mp hnear
  refine ⟨V ∩ transferStrip s T, inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin,
    hnear.mono ?_⟩
  intro η hη w hw
  have hw' : dist (f w) (f z) ≤ ε / 2 := by
    apply le_of_tendsto ((g.pointwise h hs hw.2).dist tendsto_const_nhds)
    exact hnear.mono fun v hv =>
      le_of_lt (show dist (G (raisedEnergy s v, w)) (f z) < ε / 2 from hv w hw.1)
  exact (dist_triangle_right _ _ (f z)).trans_lt
    ((add_lt_add_of_le_of_lt hw' (show dist (G (raisedEnergy s η, w)) (f z) < ε / 2
      from hη w hw.1)).trans_eq (add_halves ε))

/-- Analytic continuation of the actual upper bank of the original amplitude
through every artificial transfer cut below the delayed threshold. -/
theorem analytic (g : UpperExtension T A G) (h : HasBankValues A B) (hs : 4 ≤ s) :
    AnalyticOnNhd ℂ (bankSlice B (fun _ => true) s) (transferStrip s T) := by
  have ho := isOpen_transferStrip s T
  refine ((g.locally_uniform h hs).differentiableOn ?_ ho).analyticOnNhd ho
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact g.holomorphic.comp (f := fun w : ℂ => (raisedEnergy s η, w))
    (differentiableOn_const _ |>.prodMk differentiableOn_id) (fun _ hw => raised_mem hη hw)

/-- A single bound works on each compact subset of the widened strip for
all sufficiently small vertical displacements. -/
theorem compact_bound (g : UpperExtension T A G) (h : HasBankValues A B)
    (hs : 4 ≤ s) {K : Set ℂ} (hk : IsCompact K) (hK : K ⊆ transferStrip s T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ w ∈ K, ‖G (raisedEnergy s η, w)‖ ≤ M := by
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn ((g.analytic h hs).continuousOn.mono hK)
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    ((g.locally_uniform h hs).mono hK)
  refine ⟨max D 0 + 1, by linarith [le_max_right D (0 : ℝ)], ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one] with η hη w hw
  have hd := hη w hw
  rw [dist_comm, dist_eq_norm] at hd
  linarith only [hD w hw, hd, le_max_left D (0 : ℝ),
    norm_sub_norm_le (G (raisedEnergy s η, w)) (bankSlice B (fun _ => true) s w)]

end UpperExtension

end Froissart
