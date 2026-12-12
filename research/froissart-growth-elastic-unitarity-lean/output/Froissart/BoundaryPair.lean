module

public import Froissart.BoundaryLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gluing the four closed quadrants of an oriented analytic kernel

Only agreement with one holomorphic function on the open domain and Hölder
estimates on the four closed quadrants are input. Compatibility at their
overlaps is proved using a common path inside the domain. The finite chart
cover then gives the full joint limit, including paths crossing the real axis
of a nonincident variable arbitrarily often.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- Product of two independent slit planes. -/
def pairDomain : Set Point := {p | ¬ OnCut p.1 ∧ ¬ OnCut p.2}

/-- One of the four closed half-plane products. -/
def pairSide (u v : Bool) : Set Point := {p | OnSide u p.1 ∧ OnSide v p.2}

/-- For an argument strictly above or below the real axis, choose its actual side. -/
def chartSign (b : Bool) (z : ℂ) : Bool :=
  if z.im < 0 then false else if 0 < z.im then true else b

theorem onSide_chartSign (b : Bool) (z : ℂ) : OnSide (chartSign b z) z := by
  cases b <;> unfold chartSign <;> split_ifs <;> simp [OnSide] <;> linarith

theorem chartSign_of_onSide {b : Bool} {z : ℂ} (h : OnSide b z) : chartSign b z = b := by
  cases b <;> simp only [OnSide, chartSign] at h ⊢ <;> split_ifs at * <;> first | rfl | linarith

/-- Extend a quadrant formula to arbitrary nonincident labels. -/
def pairBank (G : Bool → Bool → Point → ℂ) (u v : Bool) (p : Point) : ℂ :=
  G (chartSign u p.1) (chartSign v p.2) p

theorem pairBank_of_side (G : Bool → Bool → Point → ℂ) {u v : Bool} {p : Point}
    (hp : p ∈ pairSide u v) : pairBank G u v p = G u v p := by
  rw [pairBank, chartSign_of_onSide hp.1, chartSign_of_onSide hp.2]

theorem isClosed_pairSide (u v : Bool) : IsClosed (pairSide u v) := by
  have h (b : Bool) : IsClosed {z : ℂ | OnSide b z} := by
    cases b
    · exact isClosed_le Complex.continuous_im continuous_const
    · exact isClosed_le continuous_const Complex.continuous_im
  exact ((h u).preimage continuous_fst).inter ((h v).preimage continuous_snd)

/-- A raw oriented kernel and its four closed charts. No relation is required
between charts at cut intersections, and a chart need not describe its complement. -/
structure PairBlock (n : ℝ) (F : Point → ℂ) (G : Bool → Bool → Point → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F pairDomain
  hermitian : ∀ p ∈ pairDomain, F (star p.1, star p.2) = star (F p)
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ pairDomain, ‖F p‖ ≤ C * (1 + ‖p.1‖ + ‖p.2‖) ^ n
  agree : ∀ u v p, p ∈ pairSide u v → p ∈ pairDomain → G u v p = F p
  holder : ∃ μ : ℝ, 0 < μ ∧ ∀ u v, CompactHolder μ (pairSide u v) (G u v)

/-- If two charts overlap off a cut, the coordinate can stay fixed. On a cut
the labels agree and a nonzero vertical translation works. -/
private theorem side_path {b b' : Bool} {z : ℂ} (hb : OnSide b z) (hb' : OnSide b' z)
    (hbb : OnCut z → b = b') :
    ∃ f : ℝ → ℂ, Tendsto f (𝓝[>] 0) (𝓝 z) ∧
      ∀ x > 0, ¬ OnCut (f x) ∧ OnSide b (f x) ∧ OnSide b' (f x) := by
  by_cases h : OnCut z
  · rw [← hbb h]
    let f := fun x : ℝ ↦ z + x * (if b then Complex.I else -Complex.I)
    refine ⟨f, ?_, ?_⟩
    · have hc : Continuous f := by unfold f; fun_prop
      simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · intro x hx
      cases b <;> simp [f, OnCut, OnSide, h.1, hx.ne', hx.le]
  · exact ⟨fun _ ↦ z, tendsto_const_nhds, fun _ _ ↦ ⟨h, hb, hb'⟩⟩

variable {n : ℝ} {F : Point → ℂ} {G : Bool → Bool → Point → ℂ}

namespace PairBlock

theorem continuousOn (h : PairBlock n F G) (u v : Bool) :
    ContinuousOn (G u v) (pairSide u v) := by
  obtain ⟨_, hμ, hH⟩ := h.holder
  exact (hH u v).continuousOn hμ

/-- The chart limit follows along all interior points in the quadrant. -/
theorem limit_on_side (h : PairBlock n F G) {p : Point} {u v : Bool}
    (hp : p ∈ pairSide u v) :
    Tendsto F (𝓝[pairDomain ∩ pairSide u v] p) (𝓝 (G u v p)) := by
  refine (((h.continuousOn u v) p hp).mono inter_subset_right).tendsto.congr' ?_
  exact eventually_mem_nhdsWithin.mono fun q hq ↦ h.agree u v q hq.2 hq.1

theorem overlap (h : PairBlock n F G) {p : Point} {u v u' v' : Bool}
    (hp : p ∈ pairSide u v) (hp' : p ∈ pairSide u' v')
    (hu : OnCut p.1 → u = u') (hv : OnCut p.2 → v = v') : G u v p = G u' v' p := by
  obtain ⟨f, hf, hsf⟩ := side_path hp.1 hp'.1 hu
  obtain ⟨g, hg, hsg⟩ := side_path hp.2 hp'.2 hv
  have ht : Tendsto (fun x ↦ (f x, g x)) (𝓝[>] 0) (𝓝 p) := hf.prodMk_nhds hg
  refine tendsto_nhds_unique
    ((h.limit_on_side hp).comp (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩))
    ((h.limit_on_side hp').comp (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨⟨(hsf x hx).1, (hsg x hx).1⟩, (hsf x hx).2.1, (hsg x hx).2.1⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨⟨(hsf x hx).1, (hsg x hx).1⟩, (hsf x hx).2.2, (hsg x hx).2.2⟩

theorem chart_value (h : PairBlock n F G) {p : Point} {u v u' v' : Bool}
    (hp : p ∈ pairSide u v) (hu : OnCut p.1 → u = u') (hv : OnCut p.2 → v = v') :
    G u v p = pairBank G u' v' p := by
  refine h.overlap hp ⟨onSide_chartSign _ _, onSide_chartSign _ _⟩ ?_ ?_
  · intro hx
    simp [chartSign, hx.1, hu hx]
  · intro hx
    simp [chartSign, hx.1, hv hx]

private theorem chart_limit (h : PairBlock n F G) {p : Point} {u v u' v' : Bool}
    (hu : OnCut p.1 → u = u') (hv : OnCut p.2 → v = v') :
    Tendsto F (𝓝[pairDomain ∩ pairSide u v] p) (𝓝 (pairBank G u' v' p)) := by
  by_cases hp : p ∈ pairSide u v
  · rw [← h.chart_value hp hu hv]
    exact h.limit_on_side hp
  · have hn : p ∉ closure (pairDomain ∩ pairSide u v) :=
      fun hx ↦ hp ((isClosed_pairSide u v).closure_eq ▸
        closure_mono (inter_subset_right (s := pairDomain) (t := pairSide u v)) hx)
    rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hn]
    exact tendsto_bot

/-- Full joint bank limit on the product of the two slit planes. -/
theorem limit (h : PairBlock n F G) (u v : Bool) (p : Point) :
    Tendsto F (𝓝[{q : Point | q ∈ pairDomain ∧
      (OnCut p.1 → OnSide u q.1) ∧ (OnCut p.2 → OnSide v q.2)}] p)
      (𝓝 (pairBank G u v p)) := by
  classical
  let a (i : Bool) := if OnCut p.1 then u else i
  let b (i : Bool) := if OnCut p.2 then v else i
  let chart (i : Bool × Bool) := pairDomain ∩ pairSide (a i.1) (b i.2)
  have ht : Tendsto F (𝓝[⋃ i, chart i] p) (𝓝 (pairBank G u v p)) := by
    rw [nhdsWithin_iUnion, tendsto_iSup]
    intro i
    exact h.chart_limit (fun hx ↦ by simp [a, hx]) (fun hx ↦ by simp [b, hx])
  refine ht.mono_left (nhdsWithin_mono p ?_)
  intro q hq
  refine mem_iUnion.mpr ⟨(chartSign true q.1, chartSign true q.2), hq.1, ?_, ?_⟩
  · dsimp [a]
    split
    · exact hq.2.1 ‹_›
    · exact onSide_chartSign _ _
  · dsimp [b]
    split
    · exact hq.2.2 ‹_›
    · exact onSide_chartSign _ _

end PairBlock

/-- Select an ordered pair of Mandelstam coordinates. -/
def pairCoordinates (j k : Channel) (p : Point) : Point := (coordinate j p, coordinate k p)

theorem dist_pairCoordinates_le (j k : Channel) (p q : Point) :
    dist (pairCoordinates j k p) (pairCoordinates j k q) ≤ 2 * dist p q :=
  max_le (dist_coordinate_le j p q) (dist_coordinate_le k p q)

/-- A single orientation in the double-spectral reconstruction. -/
theorem PairBlock.channel (h : PairBlock n F G) (hn : 0 ≤ n) (j k : Channel) :
    AnalyticBlock n (F ∘ pairCoordinates j k)
      (fun b ↦ pairBank G (b j) (b k) ∘ pairCoordinates j k) := by
  have hφ : Differentiable ℂ (pairCoordinates j k) :=
    (differentiable_coordinate j).prodMk (differentiable_coordinate k)
  have hm : MapsTo (pairCoordinates j k) domain pairDomain :=
    fun _ hp ↦ ⟨hp j, hp k⟩
  refine ⟨h.holomorphic.comp hφ.differentiableOn hm, ?_, ?_, ?_⟩
  · intro p hp
    simpa only [Function.comp_apply, pairCoordinates, coordinate_star] using
      h.hermitian _ (hm hp)
  · obtain ⟨C, hC, hc⟩ := h.growth
    refine ⟨C * (9 : ℝ) ^ n, by positivity, fun p hp ↦ ?_⟩
    refine (hc _ (hm hp)).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow (by positivity) _ hn
    dsimp only [pairCoordinates]
    linarith [norm_coordinate_le j p, norm_coordinate_le k p, norm_nonneg p.1, norm_nonneg p.2]
  · obtain ⟨μ, hμ, hH⟩ := h.holder
    refine bank_of_compactHolder hμ ?_ ?_
    · intro b p _
      have ht := (hφ.continuous.tendsto p).mono_left
        (nhdsWithin_le_nhds (s := approachSet b p))
      exact (h.limit (b j) (b k) (pairCoordinates j k p)).comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht, eventually_mem_nhdsWithin.mono
          fun _ hq ↦ ⟨hm hq.1, hq.2 j, hq.2 k⟩⟩)
    · intro l b
      have hchart : CompactHolder μ (pairSide (b j) (b k)) (pairBank G (b j) (b k)) := by
        intro K hs hK
        obtain ⟨C, hC, hbound⟩ := hH _ _ K hs hK
        refine ⟨C, hC, fun x hx y hy ↦ ?_⟩
        rw [pairBank_of_side G (hs hx), pairBank_of_side G (hs hy)]
        exact hbound _ hx _ hy
      exact hchart.comp hμ.le hφ.continuous (fun _ hp ↦ ⟨hp.2 j, hp.2 k⟩)
        (by norm_num : (0 : ℝ) ≤ 2) (dist_pairCoordinates_le j k)

/-! ## Six-term crossing reconstruction -/

/-- Sum over all ordered pairs of distinct Mandelstam coordinates. -/
def sixSum (F : Point → ℂ) (p : Point) : ℂ :=
  F (pairCoordinates .s .t p) + F (pairCoordinates .s .u p) +
  F (pairCoordinates .t .s p) + F (pairCoordinates .t .u p) +
  F (pairCoordinates .u .s p) + F (pairCoordinates .u .t p)

/-- Select the two labels belonging to the coordinates of the ordered pair. -/
def sixBanks (G : Bool → Bool → Point → ℂ) (b : Bank) (p : Point) : ℂ :=
  pairBank G (b .s) (b .t) (pairCoordinates .s .t p) +
  pairBank G (b .s) (b .u) (pairCoordinates .s .u p) +
  pairBank G (b .t) (b .s) (pairCoordinates .t .s p) +
  pairBank G (b .t) (b .u) (pairCoordinates .t .u p) +
  pairBank G (b .u) (b .s) (pairCoordinates .u .s p) +
  pairBank G (b .u) (b .t) (pairCoordinates .u .t p)

theorem sixSum_crossing (F : Point → ℂ) (p : Point) :
    sixSum F p = sixSum F (p.2, p.1) ∧ sixSum F p = sixSum F (p.1, coordinate .u p) := by
  simp only [sixSum, pairCoordinates, coordinate,
    show 4 - p.2 - p.1 = 4 - p.1 - p.2 by ring, sub_sub_cancel]
  constructor <;> ring

/-- The exponent of the oriented growth bound is unchanged. -/
theorem PairBlock.sixSumBlock (h : PairBlock n F G) (hn : 0 ≤ n) :
    AnalyticBlock n (sixSum F) (sixBanks G) :=
  (((((h.channel hn .s .t).add (h.channel hn .s .u)).add (h.channel hn .t .s)).add
    (h.channel hn .t .u)).add (h.channel hn .u .s)).add (h.channel hn .u .t)

/-- On real pairs there is no chart selection beyond the specified labels. -/
theorem pairBank_real (G : Bool → Bool → Point → ℂ) (u v : Bool) (s t : ℝ) :
    pairBank G u v (s, t) = G u v (s, t) := by
  simp [pairBank, chartSign]

theorem PairBlock.im_offCut (h : PairBlock n F G) {s t : ℝ}
    (hs : s < 4) (ht : t < 4) (u v : Bool) : (G u v (s, t)).im = 0 := by
  have hp : ((s : ℂ), (t : ℂ)) ∈ pairDomain := by simp [pairDomain, OnCut, hs, ht]
  have hq : ((s : ℂ), (t : ℂ)) ∈ pairSide u v := by
    cases u <;> cases v <;> simp [pairSide, OnSide]
  rw [h.agree _ _ _ hq hp]
  have hh := congrArg Complex.im (h.hermitian _ hp)
  simp at hh
  linarith

/-- In the physical triangle two terms have neither argument on a cut.
Both possible orientations of the remaining absorptive row are retained. -/
theorem PairBlock.upperTrace_sixBanks_im (h : PairBlock n F G)
    {s t : ℝ} (ht : t ∈ Icc (4 - s) 0) :
    (upperTrace (sixBanks G) s t).im =
      (G true true (s, t)).im + (G true true (s, ((4 - s - t : ℝ) : ℂ))).im +
      (G true true (t, s)).im + (G true true (((4 - s - t : ℝ) : ℂ), s)).im := by
  have ht₄ : t < 4 := by linarith [ht.2]
  have hu₄ : 4 - s - t < 4 := by linarith [ht.1]
  simp only [upperTrace, sixBanks, pairCoordinates, coordinate,
    show (4 : ℂ) - s - t = ((4 - s - t : ℝ) : ℂ) by push_cast; rfl,
    pairBank_real, Complex.add_im, h.im_offCut ht₄ hu₄, h.im_offCut hu₄ ht₄, add_zero]

/-- A triple of signs in s,t,u order. -/
def bankSigns (a b c : Bool) : Bank
  | .s => a
  | .t => b
  | .u => c

/-- The unnormalized t jump, with s and u signs fixed. -/
def tJump (B : Bank → Point → ℂ) (a c : Bool) (p : Point) : ℂ :=
  B (bankSigns a true c) p - B (bankSigns a false c) p

/-- Alternating difference in s and t. Divide by (2i)² to obtain a double absorption. -/
def stJump (B : Bank → Point → ℂ) (c : Bool) (p : Point) : ℂ :=
  tJump B true c p - tJump B false c p

/-- The single-spectral lift has identically vanishing double discontinuity. -/
theorem stJump_channelBanks (H : Bool → ℂ → ℂ) (c : Bool) (p : Point) :
    stJump (channelBanks H) c p = 0 := by
  simp only [stJump, tJump, bankSigns, channelBanks]
  ring

def jumpFirst (G : Bool → Bool → Point → ℂ) (b : Bool) (p : Point) : ℂ :=
  pairBank G true b p - pairBank G false b p

def jumpSecond (G : Bool → Bool → Point → ℂ) (a : Bool) (p : Point) : ℂ :=
  pairBank G a true p - pairBank G a false p

def jumpBoth (G : Bool → Bool → Point → ℂ) (p : Point) : ℂ :=
  jumpFirst G true p - jumpFirst G false p

/-- The feedback row before imposing the support gap. -/
theorem tJump_sixBanks (G : Bool → Bool → Point → ℂ) (a c : Bool) (p : Point) :
    tJump (sixBanks G) a c p =
      jumpFirst G a (pairCoordinates .t .s p) + jumpFirst G c (pairCoordinates .t .u p) +
      jumpSecond G a (pairCoordinates .s .t p) + jumpSecond G c (pairCoordinates .u .t p) := by
  simp only [tJump, sixBanks, bankSigns, jumpFirst, jumpSecond]
  ring

/-- The two orientations enter once each. In the disjoint spectral rectangles
at most one term has nonzero double jump. -/
theorem stJump_sixBanks (G : Bool → Bool → Point → ℂ) (c : Bool) (p : Point) :
    stJump (sixBanks G) c p = jumpBoth G p + jumpBoth G (p.2, p.1) := by
  simp only [stJump, tJump_sixBanks, jumpBoth, jumpFirst, jumpSecond, pairCoordinates, coordinate]
  ring

end Froissart
