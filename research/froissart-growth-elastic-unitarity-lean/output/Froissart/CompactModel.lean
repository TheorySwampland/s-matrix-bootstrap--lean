module

public import Froissart.Compact
public import Froissart.Signed
public import Froissart.Rebuild
public import Froissart.EllipseFilter
public import Froissart.RateGlobal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact bounds from the actual reconstruction

Below the high-energy cut, both orientations cannot have their energy row
active at once. Above 20, the physical trace is already given by a positive
filtered row. The single-spectrum term has no double jump, and no absorption
above the end of its window.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Model

open Scalar.Window
open Reconstruction (compactMaximum compactMaximum_nonneg)

variable {ρ : ℝ → ℝ → ℝ} {μ C S s ε M L : ℝ} {n : ℕ}

/-- On the compact strip and below the active threshold, the jump of a single
actual filter row controls the signed contribution from the heavy support. -/
theorem Input.im_transfer (h : Input ρ μ C) (Z : standard.Data)
    (hs : s ∈ Ioc (35/2:ℝ) 20) {t : ℝ} (ht : 4 < t) :
    (2 * Complex.I) * ((transferJump (trace ρ Z) s t).im : ℂ) =
      Reconstruction.transferJump (Rate.filteredChart ρ) s t := by
  have hs₀ : 0 < s := by linarith [hs.1]
  have ht₀ : 0 < t := by linarith
  have hh := signed_double (h.amplitude Z).toAnalyticBlock
    (show 4 ≤ s by linarith [hs.1]) ht.le
  have hzero := (h.regular.delayed h.delayed).transfer_zero hs₀
    (show s ≤ 144/7 by linarith [hs.2]) t
  have hj := h.family.double_jump hs₀ ht₀ false
  rw [hzero, zero_add] at hj
  have he : stJump (trace ρ Z) false (s,t) = stJump (Rate.filteredBanks ρ) false (s,t) := by
    rw [trace,stJump_add,Scalar.Window.trace,stJump_channelBanks,add_zero]
  rw [he, show stJump (Rate.filteredBanks ρ) false (s,t) = _ from hj, sq, mul_assoc (2 * Complex.I) (2 * Complex.I)] at hh
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) hh.symm

theorem Input.im_transfer_bound (h : Input ρ μ C) (Z : standard.Data)
    (hs : s ∈ Ioc (35/2:ℝ) 20) {t : ℝ} (ht : 4 < t) :
    |(transferJump (trace ρ Z) s t).im| ≤ C * t^(2-μ) := by
  have ht₀ : 0 < t := by linarith
  have he := congrArg norm (h.im_transfer Z hs ht)
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real,Real.norm_eq_abs,Reconstruction.transferJump] at he
  have hb (b : Bool) := (h.family.chart b (s:ℂ) (by cases b <;> simp [OnSide])).size t ht₀
  have ht' := (norm_sub_le _ _).trans (add_le_add (hb true) (hb false))
  linarith only [he,ht']

theorem Input.im_transfer_light (h : Input ρ μ C) (Z : standard.Data)
    (hs : s ∈ Ioc (35/2:ℝ) 20) {t : ℝ} (ht : t ∈ Ioc (4:ℝ) 18) :
    (transferJump (trace ρ Z) s t).im = 0 := by
  have he := h.im_transfer Z hs ht.1
  rw [(h.regular.delayed h.delayed).transfer_zero (by linarith [ht.1] : 0 < t)
    (by linarith [ht.2]) s] at he
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero two_ne_zero Complex.I_ne_zero))

theorem Input.high_nonneg (h : Input ρ μ C) (Z : standard.Data)
    (hs : 20 < s) (hn : Even n) : 0 ≤ (partialWave (trace ρ Z) n s).im := by
  have hs₄ : 4 < s := by linarith
  have hθ := Rate.fraction_mem (show 1 ≤ s by linarith)
  have hrow (t : ℝ) (ht : t ∈ Icc (4-s) 0) : (upperTrace (trace ρ Z) s t).im =
      Rate.row (ρ s) (Rate.degree s) (Rate.fraction s) t +
        Rate.row (ρ s) (Rate.degree s) (Rate.fraction s) (4-s-t) := by
    change (upperTrace (Rate.filteredBanks ρ) s t + upperTrace (standard.trace Z) s t).im = _
    rw [Complex.add_im, standard.high_no_absorption Z (by linarith [stop_standard]) ht, add_zero]
    exact h.regular.high_row h.family hs ht
  have hc := h.regular.continuousOn (show 0 < s by linarith)
  rw [Rate.partialWave_im_row hs₄ hn (h.amplitude Z).boundary hc hrow]
  exact mul_nonneg (sqrt_nonneg _) (Rate.rowProjection_nonneg hs₄ hc
    (h.positive _ hs) hθ _ _)

/-- All higher even spins on the critical compact strip. -/
theorem Input.signed (h : Input ρ μ C) (Z : standard.Data)
    (hs : s ∈ Ioc (35/2:ℝ) 22) (hn : Even n) (hn' : 2 ≤ n) :
    -(signedConstant (2-μ) C * exp (-(n:ℝ) * Rate.α s 18)) ≤ (partialWave (trace ρ Z) n s).im := by
  have hr := h.family.reconstruction
  have hC := (h.family.chart true 0 (by simp [OnSide])).nonneg
  rcases le_or_gt s 20 with hs'|hs'
  · have hs₀ : s ∈ Ioc (35/2:ℝ) 20 := ⟨hs.1, hs'⟩
    refine signed_transfer_bound (h.amplitude Z) hr.1.le hr.2.1 hs hn hn' hC
      (fun _ ht => (h.im_transfer_light Z hs₀ ht).ge) ?_
    intro t ht
    exact (abs_le.mp (h.im_transfer_bound Z hs₀ (by linarith : 4 < t))).1
  · exact le_trans (neg_nonpos.mpr (mul_nonneg (signedConstant_nonneg _ hC) (exp_pos _).le))
      (h.high_nonneg Z hs' hn)

theorem Input.contour (h : Input ρ μ C) {Z : standard.Data}
    (hM : C ≤ M * ε^2) (hZ : ‖Z‖ ≤ L * ε^2) (hs : 4 < s) (hsS : s ≤ S)
    {τ : ℝ} (ht : 0 < τ) (ht' : τ < 4) :
    OnContour (trace ρ Z) ε s τ (compactMaximum standard μ (4*M) L S) := by
  intro θ _
  have hv := (ellipseVertex_ellipseScale hs ht.le).trans_lt ht'
  have hn := ellipseTransfer_bounds hs.le (zero_lt_one.trans (one_lt_ellipseScale hs ht)) hv.le θ
  refine h.family.rows.correction_maximum standard Z (by linarith : 1 ≤ S)
    (by linarith only [hM]) hZ (fun _ => true)
    (s, ellipseTransfer s (ellipseScale s τ) θ) (fun j => ?_)
  cases j with
  | s =>
    rw [coordinate,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ s by linarith)]
    exact hsS
  | t => exact hn.1.trans hsS
  | u => exact hn.2.1.trans hsS

end Froissart.Model

namespace Froissart.Model

open Scalar.Window
open Reconstruction (compactMaximum compactMaximum_nonneg)

abbrev ν : ℝ := Rate.chartOrder / 2
abbrev order : ℝ := 2 - ν

def budget (M L S : ℝ) := compactMaximum standard ν (4 * Rate.chartCost M) L S

/-- A regular family at a specified point of the ball, with all constants
independent of the coupling. -/
structure Controlled (f : ℝ → ℝ → ℝ) (Z : standard.Data) (M L ε : ℝ) : Prop where
  spatial : Rate.Spatial f (M*ε^2)
  delay : Rate.DelayedRows (Rate.weighted f) (144/7)
  positive : ∀ y : ℝ, 20 < y → ∀ x ∈ Icc (4:ℝ) 18, 0 ≤ Rate.weighted f y x
  norm : ‖Z‖ ≤ L * ε^2

variable {f : ℝ → ℝ → ℝ} {Z : standard.Data} {s t S M L ε : ℝ}

theorem budget_nonneg (hM : 0 ≤ M) (hL : 0 ≤ L) (S : ℝ) : 0 ≤ budget M L S :=
  compactMaximum_nonneg _ _ _ (mul_nonneg (by norm_num) (Rate.chartCost_nonneg hM)) hL

theorem Controlled.input (h : Controlled f Z M L ε) :
    Input (Rate.weighted f) ν (Rate.chartCost (M*ε^2)) :=
  ⟨h.spatial.family,h.spatial.regularRows,h.delay,h.positive⟩

theorem Controlled.contour (h : Controlled f Z M L ε) (hs : 4 < s) (hsS : s ≤ S)
    {τ : ℝ} (ht : 0 < τ) (ht' : τ < 4) :
    OnContour (trace (Rate.weighted f) Z) ε s τ (budget M L S) :=
  h.input.contour (Rate.chartCost_mul M (ε^2)).le h.norm hs hsS ht ht'

theorem Controlled.mass (h : Controlled f Z M L ε) (hM : 0 ≤ M)
    (hs : 2 * Rate.c - Rate.τ ≤ s) :
    contourMass (trace (Rate.weighted f) Z) s (ellipseScale s Rate.τ) ≤
      Reconstruction.filterMassCost standard M L * ε^2 * Real.log s ^ (1:ℝ) * s ^ Rate.p Rate.τ := by
  rw [Real.rpow_one]
  exact h.spatial.family.filtered_mass h.spatial.regularRows standard Z hs hM
    h.spatial.toDeweighted h.norm

theorem Controlled.bound (h : Controlled f Z M L ε) (b : Bank) (p : Point) (hS : 1 ≤ S)
    (hp : ∀ j, ‖coordinate j p‖ ≤ S) :
    ‖trace (Rate.weighted f) Z b p‖ ≤ budget M L S * ε^2 := by
  have hc : 4 * Rate.chartCost (M * ε^2) ≤ 4 * Rate.chartCost M * ε^2 := by
    rw [Rate.chartCost_mul,mul_assoc]
  exact h.spatial.rows.correction_maximum standard Z hS hc h.norm b p hp

theorem Controlled.physical (h : Controlled f Z M L ε) (hs : s ∈ Icc (4:ℝ) 5)
    (ht : t ∈ Icc (4-s) 0) :
    ‖upperTrace (trace (Rate.weighted f) Z) s t‖ ≤ budget M L 5 * ε^2 := by
  apply h.bound _ _ (by norm_num : (1:ℝ) ≤ 5)
  intro j
  cases j <;> simp only [coordinate,
    show (4:ℂ)-s-t = ((4-s-t:ℝ):ℂ) by push_cast; rfl, Complex.norm_real,Real.norm_eq_abs,abs_le]
    <;> constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]

theorem Controlled.double (h : Controlled f Z M L ε) (hx : t ∈ Icc (4:ℝ) 17)
    (hs : s ∈ Icc (35/2:ℝ) 20) :
    ‖transferJump (trace (Rate.weighted f) Z) t s‖ ≤ budget M L 33 * ε^2 := by
  have hb (b : Bank) : ‖trace (Rate.weighted f) Z b (t,s)‖ ≤ budget M L 33 * ε^2 := by
    apply h.bound _ _ (by norm_num : (1:ℝ) ≤ 33)
    intro j
    cases j <;> simp only [coordinate,
      show (4:ℂ)-t-s = ((4-t-s:ℝ):ℂ) by push_cast; rfl, Complex.norm_real,Real.norm_eq_abs,abs_le]
      <;> constructor <;> linarith [hs.1,hs.2,hx.1,hx.2]
  rw [transferJump,tJump,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
  exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def signedCost (M L : ℝ) :=
  6 * budget M L 22 * 22 / (18/5) + signedConstant order (Rate.chartCost M)

theorem signedCost_nonneg (hM : 0 ≤ M) (hL : 0 ≤ L) : 0 ≤ signedCost M L := by
  unfold signedCost
  exact add_nonneg (by have := budget_nonneg hM hL 22; positivity)
    (signedConstant_nonneg _ (Rate.chartCost_nonneg hM))

theorem Controlled.signed (h : Controlled f Z M L ε) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hs : s ∈ Ioc (35/2:ℝ) 22) (n : ℕ) (hn : Even n) :
    -(signedCost M L * ε^2 * exp (-(n:ℝ) * Rate.α s 18)) ≤
      (partialWave (trace (Rate.weighted f) Z) n s).im := by
  have hc := budget_nonneg hM hL 22
  have hd := signedConstant_nonneg order (Rate.chartCost_nonneg hM)
  by_cases hz : n = 0
  · subst n
    have ha := h.input.amplitude Z
    have hs₄ : 4 < s := by linarith [hs.1]
    have he := partialWave_le_ellipseCompact ha.boundary ha.holomorphic hs₄ hs.2
      (by norm_num : (0:ℝ) < 18/5) (by norm_num) hc
      (h.contour hs₄ hs.2 (by norm_num) (by norm_num)) 0
    simp only [Nat.cast_zero,neg_zero,zero_mul,Real.exp_zero,mul_one] at he ⊢
    have hi := (neg_le_abs (partialWave (trace (Rate.weighted f) Z) 0 s).im).trans
      (Complex.abs_im_le_norm _)
    unfold signedCost
    apply neg_le_neg_iff.mp
    rw [neg_neg]
    exact (hi.trans he).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (sq_nonneg ε))
  obtain ⟨k,hk⟩ := hn
  have hh := h.input.signed Z hs (show Even n from ⟨k,hk⟩) (by omega)
  rw [Rate.chartCost_mul] at hh
  have hm : signedConstant order (Rate.chartCost M * ε^2) =
      signedConstant order (Rate.chartCost M) * ε^2 := by unfold signedConstant; ring
  change -(signedConstant order (Rate.chartCost M * ε^2) * _) ≤ _ at hh
  rw [hm] at hh
  refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)) (exp_pos _).le)) hh
  exact le_add_of_nonneg_left (by positivity)

end Froissart.Model
