module

public import Froissart.TrialBridge
public import Froissart.SeedBackground
public import Froissart.SeedBackgroundExtension
public import Froissart.SeedJump
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unscaled seed profiles from a second, more delayed summand

The compact scalar profiles require no extra smoothness assumption for
an amplitude holomorphic on the larger domain. A compact thickening and
the ball Schwarz lemma work in both complex variables simultaneously.
-/

@[expose] public section

noncomputable section

open Filter Set Metric
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedWindow

open TrialReal Scalar.Window
variable {A : Point → ℂ} {B : Trace} {p : ℝ}

/-- All points of the closed scalar window lie below the second delay. -/
def box : Set Point := {w | ∀ j : Channel, (coordinate j w).re < 19}

theorem box_open : IsOpen box := by
  have h : box = ⋂ j : Channel, {w : Point | (coordinate j w).re < 19} := by
    ext w
    simp [box]
  let : Finite Channel := Finite.of_surjective
    (![Channel.s, Channel.t, Channel.u] : Fin 3 → Channel)
    (by intro j; cases j; exact ⟨0,rfl⟩;exact ⟨1,rfl⟩;exact ⟨2,rfl⟩)
  rw [h]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (Complex.continuous_re.comp (continuous_coordinate j)) continuous_const

theorem box_subset : box ⊆ delayedDomain 19 :=
  fun _ hw j h => (hw j).not_ge h.2

def point (s : WindowBand) (z : ℝ) : Point := (s.val,Rate.transfer s.val z)

def window : Set Point := range (fun q : WindowBand × Icc (-1:ℝ) 1 => point q.1 q.2.val)

theorem window_compact : IsCompact window := by
  unfold window
  apply isCompact_range
  unfold point Rate.transfer
  fun_prop

theorem point_mem (s : WindowBand) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    point s z ∈ window := ⟨(s,⟨z,hz⟩),rfl⟩

theorem window_subset : window ⊆ box := by
  rintro _ ⟨⟨s,z⟩,rfl⟩ j
  have hs : s.val ∈ Icc (4:ℝ) (35/2) := s.property
  have hz := z.property
  have h₁ := mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hz.1)
  have h₂ := mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hz.2)
  cases j <;> simp [coordinate,point,Rate.transfer] <;> nlinarith [hs.1,hs.2]

theorem point_dist (s t : WindowBand) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    dist (point s z) (point t z) ≤ dist s t := by
  rw [point,point,Prod.dist_eq,Subtype.dist_eq s]
  simp only [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine max_le le_rfl ?_
  rw [Rate.transfer,Rate.transfer,← sub_mul,← sub_div,sub_sub_sub_cancel_right,abs_mul,abs_div]
  have h : |z-1| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |s.val-t.val|/|2|)).trans_eq
    (by norm_num)

theorem sample_eq (hd : DifferentiableOn ℂ A (delayedDomain 19)) (hb : HasBankValues A B)
    (s : WindowBand) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    sample B s z = A (point s z) := by
  have hp : point s z ∉ domain := fun h => h .s (by
    simpa [OnCut,coordinate,point] using s.property.1)
  let b : Bank := fun _ => true
  letI : (𝓝[approachSet b (point s z)] (point s z)).NeBot := approach_neBot b _
  have hc : ContinuousAt A (point s z) :=
    (hd.mono box_subset).continuousOn.continuousAt
      (box_open.mem_nhds (window_subset (point_mem s hz)))
  change B b (point s z) = A (point s z)
  exact tendsto_nhds_unique (hb.limit b (point s z) hp) hc.continuousWithinAt

theorem bounded (hd : DifferentiableOn ℂ A (delayedDomain 19)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ x ∈ window, ‖A x‖ ≤ M) ∧
      ∀ x ∈ window, ∀ y ∈ window, dist (A x) (A y) ≤ L*dist x y := by
  obtain ⟨r,hr,he⟩ := window_compact.exists_cthickening_subset_open box_open window_subset
  have hd' := hd.mono (he.trans box_subset)
  obtain ⟨M,hM⟩ := (window_compact.cthickening (r := r)).exists_bound_of_continuousOn
    hd'.continuousOn
  have hm (x : Point) (hx : x ∈ window) : ‖A x‖ ≤ |M| :=
    (hM x (closedBall_subset_cthickening hx r (mem_closedBall_self hr.le))).trans (le_abs_self _)
  refine ⟨|M|,2*|M|/r,abs_nonneg _,by positivity,hm,?_⟩
  intro x hx y hy
  rcases lt_or_ge (dist x y) r with h|h
  · have hs : ball y r ⊆ cthickening r window :=
      ball_subset_closedBall.trans (closedBall_subset_cthickening hy r)
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd'.mono hs) _ (mem_ball.mpr h)
    intro w hw
    apply mem_closedBall.mpr
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add
      ((hM _ (hs hw)).trans (le_abs_self _)) (hm y hy))
  refine (dist_le_norm_add_norm _ _).trans ((add_le_add (hm x hx) (hm y hy)).trans ?_)
  rw [← two_mul]
  exact (div_mul_cancel₀ _ hr.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left h (by positivity))

theorem angular (hd : DifferentiableOn ℂ A (delayedDomain 19)) (hb : HasBankValues A B) :
    ∃ M, AngularBound B M := by
  obtain ⟨M,L,hM,hL,hb₀,hl⟩ := bounded hd
  refine ⟨max (2*M) L,le_max_of_le_right hL,?_,?_⟩
  · intro s z hz
    rw [sample_eq hd hb s hz]
    exact (hb₀ _ (point_mem s hz)).trans (le_max_of_le_left (by linarith))
  intro s t z hz
  rw [sample_eq hd hb s hz,sample_eq hd hb t hz]
  rcases le_total (dist s t) 1 with h|h
  · have hh := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h standard.μ.property.1.le
      standard.μ.property.2.le
    rw [Real.rpow_one] at hh
    exact (hl _ (point_mem s hz) _ (point_mem t hz)).trans
      (mul_le_mul (le_max_right _ _) ((point_dist s t hz).trans hh) dist_nonneg
        (le_max_of_le_right hL))
  refine (dist_le_norm_add_norm _ _).trans
    ((add_le_add (hb₀ _ (point_mem s hz)) (hb₀ _ (point_mem t hz))).trans ?_)
  rw [← two_mul]
  exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_of_le_right hL)
    (Real.one_le_rpow h standard.μ.property.1.le))

open Background

/-- On the small window the optical summand is inside its domain.
Its regularity is supplied by the ball Schwarz lemma. -/
theorem regular (hd : DifferentiableOn ℂ A (delayedDomain 19))
    (hb : HasBankValues A B) (hr : ∀ s ∈ Ioc (4:ℝ) 17, (partialWave B 0 s).im = 0)
    {F : Profile.Input} (hf : Profile.Identifies F B) (κ : ℝ) :
    Nonempty (Model.SeedRegular (κ • productTrace + B)) := by
  obtain ⟨M,hm⟩ := angular hd hb
  obtain ⟨J,hJ⟩ := SeedJump.product_identifies
  refine ⟨⟨κ • J + F,κ • product_b + project B,κ • product_e + reserveData B,
    (hJ.smul κ).add hf,?_,?_⟩⟩
  · intro s
    change _ = _ * (κ * BoundedHolder.value product_b s + BoundedHolder.value (project B) s)
    rw [added_wave hb κ s.property.1,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,product_b_wave,hm.wave hb,speed_of_ge s.property.1]
    ring
  · intro s
    change _ * (κ * BoundedHolder.value product_e s + BoundedHolder.value (reserveData B) s) = _
    rw [added_wave hb κ s.property.1,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,← product_e_wave,← hm.reserve_wave hb hr]
    ring

theorem choose_scale (B : Trace) (K : ℝ) :
    ∃ κ : ℝ, K < κ ∧ 0 < (upperTrace (κ • productTrace + B) 4 0).re := by
  have ht : 0 < (upperTrace productTrace 4 0).re := positive_threshold (by norm_num)
  obtain ⟨κ,hκ⟩ := exists_gt (max K (-(upperTrace B 4 0).re / (upperTrace productTrace 4 0).re))
  have hw := (div_lt_iff₀ ht).mp (lt_of_le_of_lt (le_max_right _ _) hκ)
  refine ⟨κ,lt_of_le_of_lt (le_max_left _ _) hκ,?_⟩
  change 0 < (κ • upperTrace productTrace 4 0 + upperTrace B 4 0).re
  rw [Complex.real_smul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  linarith

/-- A single optical component suffices. Its low window S-wave data, the
positive summand and the bilinear kernel require no extra witnesses. -/
theorem exists_of_component {K D E c : ℝ} (ha : Amplitude Model.order A B)
    (hd : DifferentiableOn ℂ A (delayedDomain 19))
    (hc : Comparison B K D E) (hp : 0 < c)
    (ho : Tendsto (fun s => crossSection B s / (Real.log s)^2) atTop (𝓝 c))
    {F : Profile.Input} (hf : Profile.Identifies F B) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  obtain ⟨κ,hκ,ht⟩ := choose_scale B K
  have h₀ : 0 ≤ Model.order := by norm_num [Model.order,Model.ν,Rate.chartOrder]
  obtain ⟨hA,hB,hpos,⟨q,hq,hq'⟩,hlim⟩ := hc.assemble ha h₀ hκ ho
  obtain ⟨d⟩ := regular hd ha.boundary (fun s hs => hc.real s hs 0 ⟨0,rfl⟩) hf κ
  exact Model.exists_of_seed
    ⟨hA,product_extension_add (by norm_num : (17:ℝ) ≤ 19) (UpperExtension.of_same hd) κ,
      hB,ht,hpos,hq',hq,hp,hlim⟩ d

end Froissart.SeedWindow
