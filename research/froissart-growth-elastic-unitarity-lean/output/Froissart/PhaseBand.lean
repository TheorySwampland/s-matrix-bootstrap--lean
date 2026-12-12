module

public import Froissart.CompactModel
public import Froissart.Reserve
public import Froissart.State
public import Froissart.RatePhase
public import Froissart.EllipseDelayed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase preservation before solving the spectral fixed point

The S-wave defect controls the correction up to 17.5. On the remaining
compact interval below 20, strict seed absorption in the scalar channel
dominates the whole correction. Above 20, the buffered row formula gives
the two signs separately. This avoids invoking inelastic estimates for
unfixed auxiliary densities.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {A H : Point → ℂ} {B D : Trace} {p K s t x ε : ℝ}

theorem SeedInput.wave_nonneg (h : SeedInput B K) (ha : Amplitude p A B)
    (hs : 4 < s) (n : ℕ) : 0 ≤ (partialWave B n s).im := by
  rcases Nat.even_or_odd n with hn|hn
  · rcases le_or_gt s 17 with hs'|hs'
    · exact (h.real s ⟨hs,hs'⟩ n hn).ge
    · exact h.positive s hs' n hn
  · rw [ha.odd_wave hn hs.le,Complex.zero_im]

theorem continuousOn_jump_left (h : HasBankValues A B) (s : ℝ) :
    ContinuousOn (fun x : ℝ => transferJump B x s) (Ici 4) := by
  have hc (b : Bank) : ContinuousOn (fun x : ℝ => B b (x,s)) (Ici 4) := by
    refine (continuousOn_closedFace h .s b).comp (f := fun x : ℝ => ((x:ℂ),(s:ℂ)))
      (by fun_prop) ?_
    intro x hx
    refine ⟨by simpa [OnCut,coordinate] using (mem_Ici.mp hx), ?_⟩
    intro j
    cases j <;> simp [OnSide,coordinate]
  exact ((hc _).sub (hc _)).div_const _

/-- In particular the estimate extends right up to the delayed endpoint by
continuity in the actual bank labels. -/
theorem SeedInput.feedback (h : SeedInput B K) (ha : Amplitude p A B)
    (g : UpperExtension 17 A H) (hs : 4 < s) (hx : x ∈ Icc (4:ℝ) 17) :
    (transferJump B x s).im = 0 ∧
      (upperTrace B s 0).im ≤ (transferJump B x s).re ∧
      2 / √((s-4)/s) * (partialWave B 0 s).im ≤ (upperTrace B s 0).im := by
  let C : Set ℂ := {w | w.im = 0 ∧ (upperTrace B s 0).im ≤ w.re}
  have hC : IsClosed C := (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)
  have hm : MapsTo (fun x : ℝ => transferJump B x s) (Ico 4 17) C := by
    intro t ht
    have h₀ : (t:ℂ) ∈ transferStrip s 17 := by
      change (t:ℂ).re < 17 ∧ (4-(s:ℂ)-t).re < 17
      simpa using And.intro ht.2 (by linarith [ht.1] : 4-s-t < 17)
    have he : transferJump B t s = ((upperTrace B s t).im : ℂ) := by
      rw [transferJump,g.crossed_tJump ha.boundary ha.hermitian
        (fun _ hq => (ha.crossing _ hq).1) hs.le h₀,
        mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    change transferJump B t s ∈ C
    rw [he]
    exact ⟨rfl,(g.forward_le ha.boundary hs (h.wave_nonneg ha hs)
      (by linarith [ht.1]) ht.2).2⟩
  have hc := continuousOn_jump_left ha.boundary s
  have hmap : MapsTo (fun x : ℝ => transferJump B x s) (Icc 4 17) C := by
    rw [← closure_Ico (by norm_num : (4:ℝ) ≠ 17)]
    have hcont : ContinuousOn (fun x : ℝ => transferJump B x s) (closure (Ico 4 17)) :=
      hc.mono (closure_minimal Ico_subset_Ici_self isClosed_Ici)
    exact (hm.closure_of_continuousOn hcont).mono_right (by rw [hC.closure_eq])
  have hh := hmap hx
  exact ⟨hh.1,hh.2,(g.forward_le ha.boundary hs (h.wave_nonneg ha hs)
    le_rfl (by norm_num : (0:ℝ) < 17)).1⟩

theorem SeedInput.feedback_nonneg (h : SeedInput B K) (ha : Amplitude p A B)
    (g : UpperExtension 17 A H) (hs : 4 < s) (hx : x ∈ Icc (4:ℝ) 17) :
    0 ≤ (transferJump B x s).re := by
  obtain ⟨_,h₁,h₂⟩ := h.feedback ha g hs hx
  exact le_trans (mul_nonneg (by positivity) (h.wave_nonneg ha hs 0)) (h₂.trans h₁)

theorem SeedInput.compact_forward (h : SeedInput B K) (ha : Amplitude p A B)
    (g : UpperExtension 17 A H)
    (hb : ∀ s : ℝ, 17 < s → 0 < (partialWave B 0 s).im) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc (35/2:ℝ) 20, ∀ x ∈ Icc (4:ℝ) 17,
      m ≤ (transferJump B x s).re := by
  have hc : ContinuousOn (fun s => (upperTrace B s 0).im) (Icc (35/2:ℝ) 20) := by
    refine Complex.continuous_im.comp_continuousOn
      ((continuousOn_upperTrace ha.boundary).comp (f := fun s : ℝ => (s,0)) (by fun_prop) ?_)
    intro s hs
    exact (by linarith [hs.1] : 4 ≤ s)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hc
  have hs₀ : 17 < s := by linarith [hs.1]
  have hs₄ : 4 < s := by linarith
  have h₀ := (h.feedback ha g hs₄ (show (4:ℝ) ∈ Icc 4 17 by norm_num)).2.2
  have hnorm : 0 < √((s-4)/s) := by positivity
  refine ⟨(upperTrace B s 0).im, (mul_pos (by positivity) (hb s hs₀)).trans_le h₀, ?_⟩
  intro t ht x hx
  exact le_trans (isMinOn_iff.mp hmin t ht)
    (h.feedback ha g (by linarith [ht.1] : 4 < t) hx).2.1

namespace Model

open Scalar.Window

variable {ρ : ℝ → ℝ → ℝ} {μ C : ℝ} {Z : standard.Data}

/-- A nonnegative scalar absorption for the corrected row is enough on this
band. Its discontinuity need not have a sign before adding the lift. -/
theorem Input.low_sign (h : Input ρ μ C) (Z : standard.Data)
    (hs : s ∈ Ioc (4:ℝ) (35/2)) (hx : x ∈ Icc (4:ℝ) 17)
    (h₀ : 0 ≤ (partialWave (trace ρ Z) 0 s).im) :
    0 ≤ (transferJump (trace ρ Z) x s).re := by
  have hi := sWave_im_upper (h.amplitude Z).boundary hs.1
    (fun _ ht => h.compare_lift Z ⟨hs.1.le,by linarith [hs.2]⟩
      ⟨by linarith [hx.1],hx.2⟩ ht)
  exact le_trans (mul_nonneg (by positivity) h₀) hi

/-- The delayed energy support forces a real crossing input throughout
the compact portion used for the cone. -/
theorem Input.no_double (h : Input ρ μ C) (Z : standard.Data)
    (hs : s ∈ Ioc (4:ℝ) 20) (hx : x ∈ Ioc (4:ℝ) 17) :
    (transferJump (trace ρ Z) x s).im = 0 := by
  rw [h.identify Z ⟨hx.1,by linarith [hx.2]⟩ hs.1]
  exact h.delayed s (by linarith [hs.1]) (by linarith [hs.2]) x ⟨hx.1.le,by linarith [hx.2]⟩

theorem scalar_im_of_defect (h : Input ρ μ C) (ha : Amplitude p A B) (hs : 4 < s)
    (hd : (partialWave (ε • B + trace ρ Z) 0 s).im - ‖partialWave (ε • B + trace ρ Z) 0 s‖^2 =
      ε * (partialWave B 0 s).im) : 0 ≤ (partialWave (trace ρ Z) 0 s).im := by
  have ht := sq_nonneg ‖partialWave (ε • B + trace ρ Z) 0 s‖
  rw [partialWave_scale_add ha.boundary (h.amplitude Z).boundary ε 0 hs.le,
    Complex.add_im, Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hd
  rw [partialWave_scale_add ha.boundary (h.amplitude Z).boundary ε 0 hs.le] at ht
  linarith only [hd,ht]

end Model

end Froissart

namespace Froissart.Model

open Scalar.Window

variable {A H : Point → ℂ} {B : Trace} {K ε M L m s x : ℝ} {Z : standard.Data}
  {f : ℝ → ℝ → ℝ}

def UpperSigns (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 20 < s → ∀ x ∈ Icc (4:ℝ) 17,
    0 ≤ (transferJump (Rate.filteredBanks (Rate.weighted f)) x s).re ∧
    0 ≤ (transferJump (Rate.filteredBanks (Rate.weighted f)) x s).im

/-- The single-spectrum term drops out of both parts of the jump above 20. -/
theorem high_jump (Z : standard.Data) (hs : 20 < s) (x : ℝ) :
    transferJump (trace (Rate.weighted f) Z) x s =
      transferJump (Rate.filteredBanks (Rate.weighted f)) x s := by
  have he (U V : Trace) : transferJump (U+V) x s = transferJump U x s + transferJump V x s := by
    simp only [transferJump,tJump,Pi.add_apply]
    ring
  have ht : (0:ℝ) ∈ Icc (4-s) 0 := ⟨by linarith,le_rfl⟩
  rw [trace, he, scalar_jump Z (by linarith : 4 ≤ s) ht,
    standard.high_no_absorption Z (by linarith [stop_standard]) ht, Complex.ofReal_zero,add_zero]

theorem high_forward (ha : Amplitude order A B) (hseed : SeedInput B K)
    (g : UpperExtension 17 A H) (hε : 0 ≤ ε) (h : UpperSigns f)
    (Z : standard.Data) (hs : 20 < s) (hx : x ∈ Icc (4:ℝ) 17) :
    ε * (upperTrace B s 0).im ≤
      (transferJump (ε • B + trace (Rate.weighted f) Z) x s).re := by
  rw [transferJump_scale_add, high_jump Z hs, Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact le_trans (mul_le_mul_of_nonneg_left
    (hseed.feedback ha g (by linarith : 4 < s) hx).2.1 hε)
    (le_add_of_nonneg_right (h _ hs _ hx).1)

/-- The threshold reserve is needed only for the S wave, and the background
need only be strictly positive on one fixed compact interval. -/
theorem Controlled.phase (h : Controlled f Z M L ε)
    (ha : Amplitude order A B) (hseed : SeedInput B K) (g : UpperExtension 17 A H)
    (hε : 0 ≤ ε) (hsmall : budget M L 33 * ε ≤ m)
    (hforward : ∀ s ∈ Icc (35/2:ℝ) 20, ∀ x ∈ Icc (4:ℝ) 17,
      m ≤ (transferJump B x s).re)
    (hu : UpperSigns f)
    (hd : ∀ t ∈ Ioc (4:ℝ) (35/2), (partialWave (ε • B + trace (Rate.weighted f) Z) 0 t).im -
      ‖partialWave (ε • B + trace (Rate.weighted f) Z) 0 t‖^2 = ε * (partialWave B 0 t).im)
    (hx : x ∈ Ioc (4:ℝ) 17) : Quadrant (transferJump (ε • B + trace (Rate.weighted f) Z) x) := by
  intro s hs
  have hx' : x ∈ Icc (4:ℝ) 17 := ⟨hx.1.le,hx.2⟩
  have hp := hseed.feedback_nonneg ha g hs hx'
  have hi := (hseed.feedback ha g hs hx').1
  rw [transferJump_scale_add,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_mul,hi,mul_zero,sub_zero,add_zero,zero_add]
  rcases le_or_gt s 20 with hs'|hs'
  · refine ⟨?_,(h.input.no_double Z ⟨hs,hs'⟩ hx).ge⟩
    rcases le_or_gt s (35/2) with ht|ht
    · exact add_nonneg (mul_nonneg hε hp) (h.input.low_sign Z ⟨hs,ht⟩ hx'
        (scalar_im_of_defect h.input ha hs (hd s ⟨hs,ht⟩)))
    · have hs₁ : s ∈ Icc (35/2:ℝ) 20 := ⟨ht.le,hs'⟩
      have hr := (Complex.abs_re_le_norm _).trans (h.double hx' hs₁)
      linarith only [(abs_le.mp hr).1, mul_le_mul_of_nonneg_left (hforward s hs₁ x hx') hε,
        mul_le_mul_of_nonneg_right hsmall hε]
  · rw [high_jump Z hs']
    exact ⟨add_nonneg (mul_nonneg hε hp) (hu s hs' x hx').1, (hu s hs' x hx').2⟩

/-- A common small positive coupling interval suffices for every trial density
with the given bounds, even before a fixed point has been chosen. -/
theorem phase_interval (ha : Amplitude order A B) (hseed : SeedInput B K)
    (g : UpperExtension 17 A H) (hb : ∀ s : ℝ, 17 < s → 0 < (partialWave B 0 s).im)
    (M L : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε ∈ Ioc 0 R, ∀ f : ℝ → ℝ → ℝ, ∀ Z : standard.Data,
      Controlled f Z M L ε → UpperSigns f →
      (∀ t ∈ Ioc (4:ℝ) (35/2), (partialWave (ε • B + trace (Rate.weighted f) Z) 0 t).im -
        ‖partialWave (ε • B + trace (Rate.weighted f) Z) 0 t‖^2 = ε * (partialWave B 0 t).im) →
      ∀ x ∈ Ioc (4:ℝ) 17, Quadrant (transferJump (ε • B + trace (Rate.weighted f) Z) x) := by
  obtain ⟨m,hm,hg⟩ := hseed.compact_forward ha g hb
  refine ⟨m/(1+|budget M L 33|),by positivity,?_⟩
  intro ε he f Z hf hu hd x hx
  have hsmall := (le_div_iff₀ (by positivity : 0 < 1 + |budget M L 33|)).mp he.2
  refine hf.phase ha hseed g he.1.le ?_ hg hu hd hx
  linarith only [hsmall, he.1, mul_le_mul_of_nonneg_left (le_abs_self (budget M L 33)) he.1.le]

end Froissart.Model

namespace Froissart.Profile

theorem upperSigns {q : State} {M K D : ℝ} (hc : q ∈ cone) (hq : ‖q‖ ≤ M)
    (hk : Rate.MaskBound K) (hd : 0 ≤ D) :
    Model.UpperSigns (data M (Rate.bufferSize K D) q) :=
  fun _ hs _ hx => (auxiliary hc hq).feedback_quadrant hk hd (corePositive hc) hs hx

end Froissart.Profile
