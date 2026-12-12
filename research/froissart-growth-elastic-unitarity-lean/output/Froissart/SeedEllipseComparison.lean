module

public import Froissart.SeedEllipse
public import Froissart.SeedReserve
public import Froissart.BoundaryEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison with the background using the same optical trace

The delayed continuation forces the low-energy optical wave to be real.
The compact estimate controls the whole optical wave. Above the chosen
energy only its crossed remainder requires a contour bound.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedEllipse

open Set Filter MeasureTheory
open scoped Topology Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {s t T p : ℝ} {A G : Point → ℂ} {B : Trace}

/-- At the exchanged point (t,s) use (t+iη,s). It belongs to the closures
of both approach sets, since the second coordinate stays real. -/
theorem tJump_zero_of_strip (hg : UpperExtension T A G) (h : HasBankValues A B)
    (hs : 4 ≤ s) (hz : (s : ℂ) ∈ transferStrip t T) :
    tJump B true false (t, s) = 0 := by
  let path : ℝ → Point := fun η => (UpperExtension.raisedEnergy t η, s)
  have hp : ((t : ℂ), (s : ℂ)) ∉ domain :=
    fun hm => hm .t (by simpa [OnCut, coordinate] using hs)
  have hpath : Tendsto path (𝓝[>] 0) (𝓝 ((t : ℂ), (s : ℂ))) := by
    have hc : Continuous path := by unfold path UpperExtension.raisedEnergy; fun_prop
    simpa [path, UpperExtension.raisedEnergy] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlim (d : Bool) :
      Tendsto (G ∘ path) (𝓝[>] 0) (𝓝 (B (bankSigns true d false) (t, s))) := by
    refine (hg.closure_limit h (bankSigns true d false) hp).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hpath, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with η hη
    change 0 < η at hη
    have hm := UpperExtension.raised_mem hη hz
    refine ⟨hm, mem_closure_approachSet_above hm.1 ?_⟩
    intro j _
    cases j with
    | s => exact hm.1.le
    | t => cases d <;> simp [path, coordinate, bankSigns, OnSide]
    | u => simp [path, coordinate, bankSigns, OnSide, hη.le]
  exact sub_eq_zero.mpr (tendsto_nhds_unique (hlim true) (hlim false))

/-- The real-axis value follows from crossing and Hermitian analyticity.
This works for any delayed threshold T and includes the point s = 4. -/
theorem physical_real (hg : UpperExtension T A G) (h : Amplitude p A B)
    (hs : 4 ≤ s) (hu : s < T) (ht : t ∈ Icc (4 - s) 0) :
    (upperTrace B s t).im = 0 := by
  have hz : (s : ℂ) ∈ transferStrip t T := by
    change (s : ℂ).re < T ∧ (4 - (t : ℂ) - s).re < T
    simpa using And.intro hu (by linarith [ht.1] : 4 - t - s < T)
  have he := tJump_zero_of_strip hg h.boundary hs hz
  rw [Reconstruction.physical_tJump h.toAnalyticBlock
    (fun q hq => (h.crossing q hq).1) hs ht true false] at he
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero two_ne_zero Complex.I_ne_zero))

theorem partialWave_real (hg : UpperExtension T A G) (h : Amplitude p A B)
    (hs : 4 ≤ s) (hu : s < T) (n : ℕ) : (partialWave B n s).im = 0 :=
  partialWave_im_zero_of_physical h.boundary hs (fun _ ht => physical_real hg h hs hu ht) n

private theorem physical_transfer (hs : 4 ≤ s) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    (s - 4) / 2 * (z - 1) ∈ Icc (4 - s) 0 := by
  have h := sub_nonneg.mpr hs
  exact ⟨by linarith only [mul_nonneg h (sub_nonneg.mpr hz.1)],
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg h (by norm_num)) (sub_nonpos.mpr hz.2)⟩

/-- The direct function is only needed on the physical real interval.
Its integrability follows by subtracting the analytic crossed summand from
the continuous upper trace, so no extension of the direct term is required. -/
theorem partialWave_split {d w : ℂ → ℂ} (h : HasBankValues A B) (hs : 4 < s)
    (ha : AnalyticOnNhd ℂ w (transferStrip s 19))
    (he : ∀ t ∈ Icc (4 - s) 0, upperTrace B s t = d t + w t) (n : ℕ) :
    partialWave B n s = wave d n s + wave w n s := by
  let u (z : ℝ) := (s - 4) / 2 * (z - 1)
  let F (z : ℝ) := upperTrace B s (u z) * (legendre n z : ℂ)
  let W (z : ℝ) := w (transferOfCos s z) * (legendre n z : ℂ)
  have hp : Continuous (fun z : ℝ => (legendre n z : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre n)
  have hu : Continuous u := by unfold u; fun_prop
  have hF : IntervalIntegrable F volume (-1) 1 :=
    (((continuous_upperTrace h hs.le).comp hu).mul hp).intervalIntegrable _ _
  have hw : ContinuousOn (fun z : ℝ => w (transferOfCos s z)) (Icc (-1 : ℝ) 1) := by
    refine (analytic_closed hs vertex_pos.le vertex_mem.2 ha).continuousOn.comp
      Complex.continuous_ofReal.continuousOn ?_
    intro z hz
    exact (ellipseRadius_ofReal hz).trans_le
      (ellipse_sum_gt_two (one_lt_ellipseScale hs vertex_pos)).le
  have hW : IntervalIntegrable W volume (-1) 1 :=
    (hw.mul hp.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hd : (∫ z in (-1 : ℝ)..1, d (transferOfCos s z) * (legendre n z : ℂ)) =
      (∫ z in (-1 : ℝ)..1, F z) - ∫ z in (-1 : ℝ)..1, W z := by
    rw [← intervalIntegral.integral_sub hF hW]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    simp only [F, W, u, transferOfCos_real]
    rw [he _ (physical_transfer hs.le hz)]
    ring
  dsimp only [F, W, u] at hd
  rw [partialWave_rescale B n hs.le]
  unfold wave
  rw [hd, mul_sub, sub_add_cancel]

variable {Y M C K : ℝ}

/-- Use the direct sector at high energy and the crossed contour estimate.
The only low-energy assumptions are those of the delayed analytic amplitude. -/
theorem comparison (hg : UpperExtension 19 A G) (h : Amplitude p A B)
    (hY : 35 / 2 ≤ Y) (hM : 0 ≤ M) (hK : 0 ≤ K) {w : ℝ → ℂ → ℂ}
    (ha : ∀ s : ℝ, Y < s → AnalyticOnNhd ℂ (w s) (transferStrip s 19))
    (hb : ∀ s : ℝ, Y < s → ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖w s (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K / s ^ 3)
    (hd : ∀ s : ℝ, Y < s → ∀ n : ℕ, Even n → ∃ d : ℂ,
      partialWave B n s = d + wave (w s) n s ∧
        0 ≤ d.im ∧ d.im ≤ M ∧ |d.re| ≤ C * d.im) :
    ∃ k D E : ℝ, Background.Comparison B k D E := by
  obtain ⟨L, _, hL⟩ := partialWave_le_compact hg h Y
  refine Background.Comparison.of_exponential (L := L) (R := 6 * K / vertex)
    (C := C) hY hM ?_ ?_ (fun s hs n _ => hL s hs n) ?_
  · intro s hs n _
    exact partialWave_real hg h hs.1.le (by linarith [hs.2]) n
  · intro s hs n _
    exact partialWave_real hg h (by linarith [hs.1]) (by linarith [hs.2]) n
  intro s hs n hn
  obtain ⟨d, he, h₀, h₁, h₂⟩ := hd s hs n hn
  exact ⟨d, wave (w s) n s, he, h₀, h₁, h₂, wave_le_high (hY.trans hs.le)
    (ha s hs) hK (hb s hs) n⟩

/-- Version for two concrete functions. The splitting identity only has to
hold on the physical bank and does not involve freely chosen wave data. -/
theorem comparison_of_terms (hg : UpperExtension 19 A G) (h : Amplitude p A B)
    (hY : 35 / 2 ≤ Y) (hM : 0 ≤ M) (hK : 0 ≤ K) {d w : ℝ → ℂ → ℂ}
    (ha : ∀ s : ℝ, Y < s → AnalyticOnNhd ℂ (w s) (transferStrip s 19))
    (hb : ∀ s : ℝ, Y < s → ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖w s (ellipseTransfer s (ellipseScale s vertex) θ)‖ ≤ K / s ^ 3)
    (he : ∀ s : ℝ, Y < s → ∀ t ∈ Icc (4 - s) 0, upperTrace B s t = d s t + w s t)
    (hd : ∀ s : ℝ, Y < s → ∀ n : ℕ, Even n →
      0 ≤ (wave (d s) n s).im ∧ (wave (d s) n s).im ≤ M ∧
        |(wave (d s) n s).re| ≤ C * (wave (d s) n s).im) :
    ∃ k D E : ℝ, Background.Comparison B k D E := by
  refine comparison hg h hY hM hK (C := C) ha hb ?_
  intro s hs n hn
  exact ⟨wave (d s) n s, partialWave_split h.boundary (by linarith)
    (ha s hs) (he s hs) n, hd s hs n hn⟩

end Froissart.SeedEllipse
