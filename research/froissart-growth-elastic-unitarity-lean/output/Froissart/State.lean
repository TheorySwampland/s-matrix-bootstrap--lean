module

public import Froissart.Profile
public import Froissart.RateExtend
public import Froissart.Rebuild
public import Froissart.RateGlobal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The auxiliary Banach ball and its actual light rows

The lower extension, threshold majorant, and buffer have the same radius
coefficient on the entire closed ball. The diagonal operator is required
to realize exactly the physical Mandelstam integral.
-/

@[expose] public section

noncomputable section

open Set Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Profile

variable {q : State} {M K Λ ε : ℝ} {B : Trace}

theorem coreQuarter (hq : ‖q‖ ≤ M) : Rate.CoreQuarter (ofTransfer q) M := by
  intro y hy v hv _ x _
  have h₀ : 0 < y := by linarith
  exact (ofTransfer_time q hy hv x).trans (mul_le_mul_of_nonneg_right hq
    (Real.rpow_nonneg (log_nonneg ((one_le_div h₀).mpr hv)) _))

theorem auxiliary (hc : q ∈ cone) (hq : ‖q‖ ≤ M) : Rate.Auxiliary (ofTransfer q) M := by
  have hm := (norm_nonneg _).trans hq
  refine ⟨hm,?_,?_,?_,?_,?_⟩
  · intro y hy
    exact ofTransfer_at_edge hc hy (by norm_num) (by norm_num)
  · intro y hy x hx he
    exact ofTransfer_at_edge hc hy ⟨hx.1.le,hx.2⟩ ((le_div_iff₀ (sub_pos.mpr hx.1)).mp he)
  · intro y _ x _
    rw [← Real.norm_eq_abs]
    exact (point q _ _).trans hq
  · intro y _ x hx u hu
    exact (ofTransfer_space q hx hu y).trans
      (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg (abs_nonneg _) _))
  · exact fun _ hy _ hv hv' _ hx => (coreQuarter hq).relative hm hy hv hv' hx

theorem corePositive (hc : q ∈ cone) : Rate.CorePositive (ofTransfer q) :=
  fun y _ _ hx => ofTransfer_nonneg hc hx y

def data (M Λ : ℝ) (q : State) := Rate.extended (ofTransfer q) M Λ

def rows (M Λ : ℝ) (q : State) := Rate.weighted (data M Λ q)

theorem spatial (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    Rate.Spatial (data M Λ q) (Rate.extensionCost K Λ * M) :=
  (auxiliary hc hq).spatial hK hΛ

theorem stronger (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    Rate.LightQuarter (data M Λ q) (Rate.extensionCost K Λ * M) :=
  (auxiliary hc hq).extended_quarter hK hΛ (coreQuarter hq)

theorem reconstruct (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (hK : Rate.MaskBound K) (hΛ : 0 ≤ Λ) :
    Model.Input (rows M Λ q) (Rate.chartOrder/2)
      (Rate.chartCost (Rate.extensionCost K Λ * M)) := by
  have ha := spatial hc hq hK hΛ
  exact ⟨ha.family,ha.regularRows,Rate.delay_target _ _ _,fun y hy _ hx =>
    (auxiliary hc hq).weighted_positive (corePositive hc) hΛ (by linarith : 4 ≤ y) hx⟩

/-- Real scalar weight in physical transfer variables. -/
def weight (x y : ℝ) := y ^ Rate.p x * ((1 + log (y / 4))⁻¹)^2

def lift (F : Input) (x : X) (y : ℝ) : ℂ :=
  (weight x y : ℂ) * read F x (variableTime y)

def density (q : State) (x : X) (y : ℝ) : ℝ := weight x y * ofTransfer q y x

theorem weight_pos (x : ℝ) {y : ℝ} (hy : 4 ≤ y) : 0 < weight x y := by
  have hy₀ : 0 < y := by linarith
  have hlog := log_nonneg ((one_le_div (by norm_num : (0:ℝ)<4)).mpr hy)
  unfold weight
  positivity

abbrev Kernel := Input →L[ℝ] Input →L[ℝ] State

/-- This is the only identification required from the bounded bilinear
extension. Its sign properties will be proved from the physical kernel. -/
structure Realizes (Q : Kernel) : Prop where
  threshold : ∀ F : Input, ∀ x : X, x.val = 4 → ∀ z : Time, read (Q F F) x z = 0
  physical : ∀ F : Input, ∀ x : X, 4 < x.val → ∀ y : ℝ, 4 ≤ y →
    density (Q F F) x y = quadratic x (lift F x) y

def Identifies (F : Input) (B : Trace) : Prop :=
  ∀ x : X, 4 < x.val → ∀ y : ℝ, 4 < y → lift F x y = transferJump B x y

theorem variableTime_energy (z : Time) : variableTime (energy z) = z := by
  apply Subtype.ext
  rw [variableTime_val (energy_ge z), energy, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),
    log_exp]

theorem Realizes.support {Q : Kernel} (h : Realizes Q) (F : Input)
    (x : X) (z : Time) (he : energy z * (x.val-4) ≤ 16*x.val) : read (Q F F) x z = 0 := by
  rcases eq_or_lt_of_le x.property.1 with heq|hx
  · exact h.threshold F x heq.symm z
  have ht := (le_div_iff₀ (sub_pos.mpr hx)).mpr he
  have hv := h.physical F x hx _ (energy_ge z)
  rw [quadratic_vanish hx ht,density,ofTransfer_eq,variableTime_energy] at hv
  exact (mul_eq_zero.mp hv).resolve_left (weight_pos _ (energy_ge z)).ne'

theorem Realizes.maps {Q : Kernel} (h : Realizes Q) {F : Input} (hi : Identifies F B)
    (hp : ∀ x ∈ Ioc (4:ℝ) 17, Quadrant (transferJump B x)) : Q F F ∈ cone := by
  refine ⟨h.support F, ?_⟩
  intro x z hx'
  rcases eq_or_lt_of_le x.property.1 with heq|hx
  · exact (h.threshold F x heq.symm z).ge
  have hv := h.physical F x hx _ (energy_ge z)
  rw [density,ofTransfer_eq,variableTime_energy] at hv
  apply nonneg_of_mul_nonneg_right _ (weight_pos x (energy_ge z))
  rw [hv]
  apply quadratic_nonneg hx
  intro u v hu hv'
  have hh : Quadrant (lift F x) := by
    intro w hw
    rw [hi x hx w hw]
    exact hp x ⟨hx,hx'⟩ w hw
  exact hh.pair u v hu hv'

theorem quadratic_congr {f g : ℝ → ℂ} {x y : ℝ} (he : ∀ t : ℝ, 4 < t → f t = g t) :
    quadratic x f y = quadratic x g y := by
  unfold quadratic integratePair
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_spectrum_pair] with v hv
  simp only [phasePair,he v.1 hv.1,he v.2 hv.2]

theorem Realizes.fixed {Q : Kernel} (h : Realizes Q) {F : Input}
    (hc : q ∈ cone) (hq : ‖q‖ ≤ M) (he : q = Q F F)
    {Z : Scalar.Window.standard.Data}
    (hi : Identifies F (ε • B + Model.trace (rows M Λ q) Z))
    (hp : ∀ x ∈ Ioc (4:ℝ) 17, Quadrant
      (transferJump (ε • B + Model.trace (rows M Λ q) Z) x)) :
    Model.Fixed B (rows M Λ q) Z ε := by
  have hr := auxiliary hc hq
  have hqeq (x : X) (hx : 4 < x.val) (y : ℝ) (hy : 4 < y) :
      Rate.weighted (ofTransfer q) y x =
      quadratic x (transferJump (ε • B + Model.trace (rows M Λ q) Z) x) y := by
    rw [Rate.weighted_eq _ hy.le]
    change density q x y = _
    exact (congrArg (fun g => density g x y) he).trans
      ((h.physical F x hx y hy.le).trans (quadratic_congr (hi x hx)))
  refine ⟨?_,?_,hp⟩
  · intro x hx y hy
    exact (hr.weighted_agree hy.le ⟨hx.1.le,hx.2⟩ Λ).trans
      (hqeq ⟨x,hx.1.le,by linarith [hx.2]⟩ hx.1 y hy)
  · intro x hx y hy
    have hx' : 4 < x := by linarith [hx.1]
    exact (hqeq ⟨x,hx'.le,hx.2⟩ hx' y hy).symm.le.trans
      (hr.weighted_majorant hy.le ⟨hx.1.le,hx.2⟩ Λ)

end Froissart.Profile
