module

public import Froissart.BoundaryPair
public import Froissart.Landau
public import Froissart.Wave
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

section

/-! # Physical transfer variables in the Mandelstam product -/

open MeasureTheory Real Set Filter

namespace Froissart

/-- Transfer-to-angle map in the original projection. -/
def angle (s t : ℝ) : ℝ := 1 + 2 * t / (s - 4)

/-- Midpoint between the two Landau roots, in transfer units. -/
def centre (s x y : ℝ) : ℝ := (s - 4) / 2 * (angle s x * angle s y - 1)

/-- Half the distance between the two roots, in transfer units. -/
def width (s x y : ℝ) : ℝ :=
  (s - 4) / 2 * (radial (angle s x) * radial (angle s y))

def edge (s x y : ℝ) : ℝ := centre s x y + width s x y

/-- The even-spin kernel without the overall factor 2/(π√(s(s-4))). -/
def mandelstam (s x y t : ℝ) : ℝ :=
  if edge s x y < t then landauDensity (centre s x y) (width s x y) t else 0

def weightQ (s : ℝ) (n : ℕ) (t : ℝ) : ℝ := qLeg n (angle s t)

variable {s x y t : ℝ}

theorem angle_gt (hs : 4 < s) (ht : 0 < t) : 1 < angle s t :=
  lt_add_of_pos_right _ (div_pos (by positivity) (sub_pos.mpr hs))

theorem weightQ_pos (hs : 4 < s) (ht : 0 < t) (n : ℕ) : 0 < weightQ s n t :=
  qLeg_pos n (angle_gt hs ht)

@[fun_prop] theorem measurable_qLeg (n : ℕ) : Measurable (qLeg n) := by
  have h : Measurable (Function.uncurry (heinePower n)) := by
    unfold Function.uncurry heinePower heineBase radial
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable

@[fun_prop] theorem measurable_weightQ (s : ℝ) (n : ℕ) : Measurable (weightQ s n) :=
  (measurable_qLeg n).comp (show Measurable (angle s) by unfold angle; fun_prop)

@[fun_prop] theorem measurable_mandelstam (s : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => mandelstam s p.1.1 p.1.2 p.2) := by
  unfold mandelstam
  apply Measurable.ite
  · apply measurableSet_lt
    · unfold edge centre width angle radial
      fun_prop
    · fun_prop
  · unfold landauDensity centre width angle radial
    fun_prop
  · fun_prop

theorem width_pos (hs : 4 < s) (hx : 0 < x) (hy : 0 < y) :
    0 < width s x y :=
  mul_pos (half_pos (sub_pos.mpr hs))
    (mul_pos (radial_pos (angle_gt hs hx)) (radial_pos (angle_gt hs hy)))

theorem centre_eq (hs : 4 < s) (x y : ℝ) :
    centre s x y = x + y + 2 * x*y / (s-4) := by
  unfold centre angle
  field_simp
  ring

theorem width_eq (hs : 4 < s) (hx : 0 < x) (hy : 0 < y) :
    width s x y = 2 / (s-4) * √(x*y*(x+(s-4))*(y+(s-4))) := by
  have ha := sub_pos.mpr hs
  apply (sq_eq_sq₀ (width_pos hs hx hy).le (by positivity)).mp
  rw [width, mul_pow, mul_pow, radial_sq (angle_gt hs hx), radial_sq (angle_gt hs hy),
    mul_pow, Real.sq_sqrt (by positivity)]
  unfold angle
  field_simp
  ring

theorem edge_lower (hs : 4 < s) (hx : 4 ≤ x) (hy : 4 ≤ y) :
    16*s/(s-4) ≤ edge s x y := by
  have ha := sub_pos.mpr hs
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  rw [edge, centre_eq hs, width_eq hs hx' hy']
  have h : 4 * (4 + (s-4)) ≤ √(x*y*(x+(s-4))*(y+(s-4))) := by
    apply le_sqrt_of_sq_le
    calc
      _ = 4*4*(4+(s-4))*(4+(s-4)) := by ring
      _ ≤ _ := by gcongr
  calc
    _ = 4 + 4 + 2 * 4 * 4 / (s-4) + 2/(s-4)*(4*(4+(s-4))) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem mandelstam_nonneg (hs : 4 < s) (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    0 ≤ mandelstam s x y t := by
  unfold mandelstam
  split
  · exact (landauDensity_pos (width_pos hs hx hy) (by assumption)).le
  · exact le_rfl

theorem mandelstam_vanish (hs : 4 < s) (hx : 4 ≤ x) (hy : 4 ≤ y)
    (ht : t ≤ 16*s/(s-4)) : mandelstam s x y t = 0 :=
  by simp [mandelstam, not_lt.mpr (ht.trans (edge_lower hs hx hy))]

theorem edge_gt_four (hs : 4 < s) (hx : 4 ≤ x) (hy : 4 ≤ y) : 4 < edge s x y :=
  lt_of_lt_of_le ((lt_div_iff₀ (sub_pos.mpr hs)).mpr (by linarith)) (edge_lower hs hx hy)

/-- The change of transfer units cancels exactly against the square-root density. -/
theorem weightQ_mul (n : ℕ) (hs : 4 < s) (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (∫ t in Ioi 4, weightQ s n t * mandelstam s x y t) =
      weightQ s n x * weightQ s n y := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have h : (fun t => weightQ s n t * mandelstam s x y t) =
      (Ioi (edge s x y)).indicator
        (fun t => weightQ s n t * landauDensity (centre s x y) (width s x y) t) := by
    funext t
    by_cases ht : edge s x y < t <;> simp [mandelstam, ht]
  have hi : Ioi 4 ∩ Ioi (edge s x y) = Ioi (edge s x y) :=
    inter_eq_right.mpr (Ioi_subset_Ioi (edge_gt_four hs hx hy).le)
  rw [h, setIntegral_indicator measurableSet_Ioi, hi, edge,
    landau_integral (centre s x y) (width_pos hs hx' hy') (weightQ s n)]
  unfold weightQ
  rw [qLeg_mul_rapidity n (angle_gt hs hx') (angle_gt hs hy')]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => congrArg (qLeg n) ?_
  rw [centre, width, rapidity]
  change 1 + 2 * _ / (s-4) = _
  have ha := sub_pos.mpr hs
  field_simp
  ring

theorem integrableOn_weightQ_mul (n : ℕ) (hs : 4 < s) (hx : 4 ≤ x) (hy : 4 ≤ y) :
    IntegrableOn (fun t => weightQ s n t * mandelstam s x y t) (Ioi 4) := by
  apply Integrable.of_integral_ne_zero
  rw [weightQ_mul n hs hx hy]
  exact (mul_pos (weightQ_pos hs (by linarith : 0 < x) n)
    (weightQ_pos hs (by linarith : 0 < y) n)).ne'

end Froissart

end

section

/-!
# Fubini and the Froissart–Gribov projection of the quadratic kernel

The input has one weighted L¹ hypothesis on the physical half-line. The
unbounded three-variable exchange and absolute convergence of the output
are conclusions. No elastic identity is assumed here.
-/

open MeasureTheory Real Set Filter

namespace Froissart

/-- Integration starts at the actual two-particle threshold. -/
def spectrum : Measure ℝ := volume.restrict (Ioi (4 : ℝ))

instance : SigmaFinite spectrum := by unfold spectrum; infer_instance

theorem ae_spectrum : ∀ᵐ t ∂spectrum, 4 < t := ae_restrict_mem measurableSet_Ioi

theorem ae_spectrum_pair :
    ∀ᵐ p ∂spectrum.prod spectrum, 4 < p.1 ∧ 4 < p.2 := by
  unfold spectrum
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

/-- The inner double integral, before applying the positive normalization. -/
def integratePair (s : ℝ) (a : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, mandelstam s p.1 p.2 t * a p ∂spectrum.prod spectrum

/-- The general weighted kernel exchange. The factor `a` can be signed. -/
theorem weightQ_exchange {s : ℝ} (hs : 4 < s) (n : ℕ)
    {a : ℝ × ℝ → ℝ} (ha : Measurable a)
    (h : Integrable (fun p => (weightQ s n p.1 * weightQ s n p.2) * a p)
      (spectrum.prod spectrum)) :
    (∀ᵐ t ∂spectrum, Integrable (fun p : ℝ × ℝ => mandelstam s p.1 p.2 t * a p)
      (spectrum.prod spectrum)) ∧
    Integrable (fun t => weightQ s n t * integratePair s a t) spectrum ∧
    (∫ t, weightQ s n t * integratePair s a t ∂spectrum) =
      ∫ p, (weightQ s n p.1 * weightQ s n p.2) * a p ∂spectrum.prod spectrum := by
  let W := weightQ s n
  let K (p : ℝ × ℝ) (t : ℝ) := mandelstam s p.1 p.2 t
  let F (p : ℝ × ℝ) (t : ℝ) := W t * K p t * a p
  have hm : Measurable (Function.uncurry F) :=
    ((measurable_weightQ s n |>.comp measurable_snd).mul (measurable_mandelstam s)).mul
      (ha.comp measurable_fst)
  have hp (p : ℝ × ℝ) (h₁ : 4 < p.1) (h₂ : 4 < p.2) :
      (∫ t, ‖F p t‖ ∂spectrum) = ‖W p.1 * W p.2 * a p‖ := by
    have hw (u : ℝ) (hu : 4 < u) : 0 < W u := weightQ_pos hs (by linarith) n
    have he : (fun t => ‖F p t‖) =ᵐ[spectrum] fun t => W t * K p t * ‖a p‖ := by
      filter_upwards [ae_spectrum] with t ht
      have hk : 0 ≤ K p t := mandelstam_nonneg hs (by linarith) (by linarith) t
      exact (norm_mul _ _).trans (by rw [Real.norm_of_nonneg (mul_nonneg (hw t ht).le hk)])
    rw [integral_congr_ae he, integral_mul_const, norm_mul,
      Real.norm_of_nonneg (mul_pos (hw _ h₁) (hw _ h₂)).le]
    exact congrArg (· * ‖a p‖) (weightQ_mul n hs h₁.le h₂.le)
  have hi : Integrable (Function.uncurry F) ((spectrum.prod spectrum).prod spectrum) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, h.norm.congr ?_⟩
    · filter_upwards [ae_spectrum_pair] with p hq
      exact (integrableOn_weightQ_mul n hs hq.1.le hq.2.le).mul_const (a p)
    · filter_upwards [ae_spectrum_pair] with p hq
      exact (hp p hq.1 hq.2).symm
  have he : (fun t => ∫ p, F p t ∂spectrum.prod spectrum) =
      fun t => weightQ s n t * integratePair s a t := by
    funext t
    dsimp only [F, W, K, integratePair]
    simp_rw [mul_assoc, integral_const_mul]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi.prod_left_ae, ae_spectrum] with t ht ht4
    have hw : 0 < W t := weightQ_pos hs (by linarith) n
    change Integrable (fun p => W t * K p t * a p) (spectrum.prod spectrum) at ht
    simp_rw [mul_assoc] at ht
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hw.ne') _).mp ht
  · rw [← he]
    exact hi.integral_prod_right
  · rw [← he, ← integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [ae_spectrum_pair] with p hp'
    dsimp only [F]
    rw [integral_mul_const]
    exact congrArg (· * a p) (weightQ_mul n hs hp'.1.le hp'.2.le)

/-- Real part of the product of two opposite-bank inputs. -/
def phasePair (f : ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (f p.1).re * (f p.2).re + (f p.1).im * (f p.2).im

def projectionFactor (s : ℝ) : ℝ := 2 / (π * √(s * (s-4)))

theorem projectionFactor_pos {s : ℝ} (hs : 4 < s) : 0 < projectionFactor s := by
  have : 0 < s := by linarith
  unfold projectionFactor
  positivity

/-- Transfer discontinuity projected in the normalization of the even waves. -/
def fg (s : ℝ) (n : ℕ) (f : ℝ → ℂ) : ℂ :=
  (projectionFactor s : ℂ) * ∫ t, (weightQ s n t : ℂ) * f t ∂spectrum

def quadratic (s : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  projectionFactor s * integratePair s (phasePair f) t

/-- The phase-cone condition is used only for a pointwise sign, not for the product identity. -/
theorem quadratic_nonneg {s : ℝ} (hs : 4 < s) {f : ℝ → ℂ}
    (hf : ∀ x y : ℝ, 4 < x → 4 < y → 0 ≤ phasePair f (x,y)) (t : ℝ) :
    0 ≤ quadratic s f t := by
  apply mul_nonneg (projectionFactor_pos hs).le
  apply integral_nonneg_of_ae
  filter_upwards [ae_spectrum_pair] with p hp
  exact mul_nonneg (mandelstam_nonneg hs (by linarith [hp.1]) (by linarith [hp.2]) t)
    (hf _ _ hp.1 hp.2)

theorem quadratic_vanish {s t : ℝ} (hs : 4 < s) (ht : t ≤ 16*s/(s-4)) (f : ℝ → ℂ) :
    quadratic s f t = 0 := by
  unfold quadratic integratePair
  suffices he : (fun p : ℝ × ℝ => mandelstam s p.1 p.2 t * phasePair f p)
      =ᵐ[spectrum.prod spectrum] fun _ => (0 : ℝ) by
    rw [integral_congr_ae he, integral_zero, mul_zero]
  filter_upwards [ae_spectrum_pair] with p hp
  simp only [mandelstam_vanish hs hp.1.le hp.2.le ht, zero_mul]

/-- The Mandelstam quadratic map diagonalizes to the squared norm of the
Froissart–Gribov projection, without assuming unitarity. -/
theorem quadratic_projection {s : ℝ} (hs : 4 < s) (n : ℕ) {f : ℝ → ℂ}
    (hf : Measurable f)
    (hi : Integrable (fun t => (weightQ s n t : ℂ) * f t) spectrum) :
    (∀ᵐ t ∂spectrum, Integrable (fun p : ℝ × ℝ =>
      mandelstam s p.1 p.2 t * phasePair f p) (spectrum.prod spectrum)) ∧
    Integrable (fun t => weightQ s n t * quadratic s f t) spectrum ∧
    projectionFactor s * (∫ t, weightQ s n t * quadratic s f t ∂spectrum) =
      ‖fg s n f‖ ^ 2 := by
  let g := fun t => (weightQ s n t : ℂ) * f t
  let u := fun t => (g t).re
  let v := fun t => (g t).im
  have hu : Integrable u spectrum := hi.re
  have hv : Integrable v spectrum := hi.im
  have hm : Measurable (phasePair f) := by
    unfold phasePair
    fun_prop
  have he : (fun p : ℝ × ℝ => weightQ s n p.1 * weightQ s n p.2 * phasePair f p) =
      (fun p => u p.1 * u p.2 + v p.1 * v p.2) := by
    funext p
    simp only [phasePair, u, v, g, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hh := (hu.mul_prod hu).add (hv.mul_prod hv)
  obtain ⟨h₀,h₁,h₂⟩ := weightQ_exchange hs n hm (by rw [he]; exact hh)
  have h₃ : (fun t => weightQ s n t * quadratic s f t) =
      fun t => projectionFactor s * (weightQ s n t * integratePair s (phasePair f) t) := by
    funext t
    exact mul_left_comm _ _ _
  rw [h₃]
  refine ⟨h₀, h₁.const_mul _, ?_⟩
  rw [integral_const_mul, h₂, he, integral_add (hu.mul_prod hu) (hv.mul_prod hv),
    integral_prod_mul u u, integral_prod_mul v v, fg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (projectionFactor_pos hs).le, mul_pow, Complex.sq_norm,
    Complex.normSq_apply]
  have hr : (∫ t, u t ∂spectrum) = (∫ t, g t ∂spectrum).re := integral_re hi
  have him : (∫ t, v t ∂spectrum) = (∫ t, g t ∂spectrum).im := integral_im hi
  rw [hr, him]
  dsimp only [g]
  ring

end Froissart

end

section

/-!
# Weighted integrability is automatic below order two

The transfer input is fixed by the two t-lips of the same amplitude on the
upper s-bank. For every n ≥ 2, Heine's formula bounds the kernel by the inverse
third power of the transfer. Only strict subquadratic global growth is used.
-/

open Set Real MeasureTheory Filter
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {s t p : ℝ} {n : ℕ} {A : Point → ℂ} {B : Bank → Point → ℂ}

theorem qLeg_zero_le {x : ℝ} (hx : 1 < x) : qLeg 0 x ≤ (x-1)⁻¹ := by
  rw [qLeg_zero hx]
  have hd := sub_pos.mpr hx
  refine (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos
    (show 0 < (x + 1)/(x - 1) by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp
  ring

theorem qLeg_cubic {x : ℝ} (hx : 1 < x) (hn : 2 ≤ n) :
    qLeg n x ≤ ((x-1)^3)⁻¹ := by
  have hp := sub_pos.mpr hx
  have he : qLeg n x ≤ ((x-1)^2)⁻¹ * qLeg 0 x := by
    rw [qLeg, qLeg, ← integral_const_mul]
    refine integral_mono (integrableOn_heinePower n hx)
      ((integrableOn_heinePower 0 hx).const_mul _) fun u => ?_
    have hb : x ≤ heineBase x u := le_add_of_nonneg_right
      (mul_nonneg (radial_pos hx).le (cosh_pos u).le)
    have h : (x-1)^2 ≤ heineBase x u ^ n :=
      (pow_le_pow_left₀ hp.le (by linarith : x-1 ≤ heineBase x u) 2).trans
        (pow_le_pow_right₀ (hx.le.trans hb) hn)
    rw [heinePower, heinePower, zero_add, pow_one, pow_succ _ n, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h)
      (inv_pos.mpr (heineBase_pos hx u)).le
  refine he.trans ((mul_le_mul_of_nonneg_left (qLeg_zero_le hx)
    (show 0 ≤ ((x-1)^2)⁻¹ by positivity)).trans_eq ?_)
  rw [show (3:ℕ) = 2+1 from rfl, pow_succ (x-1) 2, mul_inv]

theorem weightQ_le (hs : 4 < s) (ht : 0 < t) (hn : 2 ≤ n) :
    weightQ s n t ≤ ((s-4)/2)^3 * (t^3)⁻¹ := by
  refine (qLeg_cubic (angle_gt hs ht) hn).trans_eq ?_
  rw [angle, add_sub_cancel_left]
  field_simp

/-- Absorption across t, at fixed upper s. The u label is immaterial on t>4. -/
def transferJump (B : Bank → Point → ℂ) (s t : ℝ) : ℂ :=
  tJump B true false (s,t) / (2 * Complex.I)

theorem continuous_transferJump (h : HasBankValues A B) (hs : 4 ≤ s) :
    Continuous (transferJump B s) := by
  have hc (b : Bank) : Continuous (fun t : ℝ => B b (s,t)) := by
    refine (continuousOn_closedFace h .s b).comp_continuous
      (f := fun t : ℝ => ((s:ℂ), (t:ℂ))) (by fun_prop) ?_
    intro t
    refine ⟨by simpa [coordinate, OnCut] using hs, ?_⟩
    intro j
    cases j <;> simp [coordinate, OnSide]
  exact ((hc _).sub (hc _)).div_const _

theorem transferJump_bound (h : AnalyticBlock p A B) (hp : 0 ≤ p) (hs : 4 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 4 < t → ‖transferJump B s t‖ ≤ C * t ^ p := by
  obtain ⟨C,hC,hg⟩ := h.growth
  have hs₀ : 0 ≤ s := by linarith
  refine ⟨C * (s+2)^p, by positivity, fun t ht => ?_⟩
  have ht₀ : 0 < t := by linarith
  have hb (b : Bank) : ‖B b (s,t)‖ ≤ C * (1 + s + t)^p := by
    have hdom : ((s:ℂ),(t:ℂ)) ∉ domain :=
      fun hc => hc .s (by simpa [OnCut,coordinate] using hs)
    simpa only [Complex.norm_real, Real.norm_of_nonneg hs₀, Real.norm_of_nonneg ht₀.le]
      using bank_norm_le h.boundary hg b hdom
  have hh : 1 + s + t ≤ (s+2)*t := by nlinarith
  rw [transferJump, tJump, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [add_self_div_two, mul_assoc, ← Real.mul_rpow (by positivity) ht₀.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh hp) hC

theorem integrable_transferJump (h : AnalyticBlock p A B)
    (hp : 0 ≤ p) (hp' : p < 2) (hs : 4 < s) (hn : 2 ≤ n) :
    Integrable (fun t => (weightQ s n t : ℂ) * transferJump B s t) spectrum := by
  obtain ⟨C,hC,hg⟩ := transferJump_bound h hp hs.le
  have hd := sub_pos.mpr hs
  have hi := integrableOn_Ioi_rpow_of_lt (show p-3 < -1 by linarith)
    (by norm_num : (0:ℝ)<4)
  refine Integrable.mono' (hi.const_mul (((s-4)/2)^3*C))
    (((Complex.continuous_ofReal.measurable.comp (measurable_weightQ s n)).mul
      (continuous_transferJump h.boundary hs.le).measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_spectrum] with t ht
  have ht₀ : 0 < t := by linarith
  have hw := weightQ_pos hs ht₀ n
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
  refine (mul_le_mul (weightQ_le hs ht₀ hn) (hg t ht) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.rpow_sub ht₀, Real.rpow_ofNat]
  ring

end Froissart

end

section

/-!
# Higher-wave elastic defect

The product in the fixed-point equation uses the discontinuity of the *total*
amplitude. The comparison density comes from the correction alone. The seed
absorption in the short region between the delayed and auxiliary thresholds
is therefore retained separately.
-/

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open MeasureTheory Set Filter

namespace Froissart

variable {p ε s : ℝ} {n : ℕ} {A C : Point → ℂ} {B D : Bank → Point → ℂ}

/-- Froissart–Gribov inversion at the boundary in the normalization of Atlas 61.
This property is a separate analytic obligation. -/
def Inversion (B : Bank → Point → ℂ) (s : ℝ) (n : ℕ) : Prop :=
  partialWave B n s = fg s n (transferJump B s)

theorem jump_square (h : AnalyticBlock p A B) (hp : 0 ≤ p) (hp' : p < 2)
    (hs : 4 < s) (hn : 2 ≤ n) (hi : Inversion B s n) :
    Integrable (fun t => weightQ s n t * quadratic s (transferJump B s) t) spectrum ∧
    projectionFactor s * (∫ t, weightQ s n t * quadratic s (transferJump B s) t ∂spectrum) =
      ‖partialWave B n s‖ ^ 2 := by
  rw [show partialWave B n s = _ from hi]
  exact (quadratic_projection hs n (continuous_transferJump h.boundary hs.le).measurable
    (integrable_transferJump h hp hp' hs hn)).2

theorem jump_im (h : AnalyticBlock p A B) (hp : 0 ≤ p) (hp' : p < 2)
    (hs : 4 < s) (hn : 2 ≤ n) (hi : Inversion B s n) :
    Integrable (fun t => weightQ s n t * (transferJump B s t).im) spectrum ∧
    projectionFactor s * (∫ t, weightQ s n t * (transferJump B s t).im ∂spectrum) =
      (partialWave B n s).im := by
  have hw := integrable_transferJump h hp hp' hs hn
  have he : (fun t => weightQ s n t * (transferJump B s t).im) =
      fun t => RCLike.im ((weightQ s n t : ℂ) * transferJump B s t) := by
    funext t
    simp [RCLike.im_to_complex]
  rw [he, show partialWave B n s = _ from hi, fg, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
  exact ⟨hw.im, congrArg (projectionFactor s * ·) (integral_im hw)⟩

/-- Difference between the physical correction density and the total quadratic image. -/
def difference (ε : ℝ) (B D : Bank → Point → ℂ) (s t : ℝ) : ℝ :=
  (transferJump D s t).im - quadratic s (transferJump (ε • B + D) s) t

theorem higher_defect (h : Amplitude p A B) (h' : Amplitude p C D)
    (hp : 0 ≤ p) (hp' : p < 2) (hs : 4 < s) (hn : 2 ≤ n)
    (hfull : Inversion (ε • B + D) s n) (hcorr : Inversion D s n) :
    (partialWave (ε • B + D) n s).im - ‖partialWave (ε • B + D) n s‖ ^ 2 =
      ε * (partialWave B n s).im +
      projectionFactor s * (∫ t, weightQ s n t * difference ε B D s t ∂spectrum) := by
  obtain ⟨h₁, he⟩ := jump_square ((h.smul ε).add h').toAnalyticBlock hp hp' hs hn hfull
  obtain ⟨h₂, hd⟩ := jump_im h'.toAnalyticBlock hp hp' hs hn hcorr
  rw [← he, partialWave_scale_add h.boundary h'.boundary ε n hs.le,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp only [difference, mul_sub]
  rw [integral_sub h₂ h₁, mul_sub, hd]
  ring

/-- Sufficient conditions for exact elasticity through the delayed threshold. -/
theorem higher_elastic (h : Amplitude p A B) (h' : Amplitude p C D)
    (hp : 0 ≤ p) (hp' : p < 2) (hs : 4 < s) (hn : 2 ≤ n)
    (hfull : Inversion (ε • B + D) s n) (hcorr : Inversion D s n)
    (hreal : (partialWave B n s).im = 0)
    (heq : ∀ t : ℝ, 4 < t → difference ε B D s t = 0) :
    (partialWave (ε • B + D) n s).im = ‖partialWave (ε • B + D) n s‖ ^ 2 := by
  have hzero : (fun t => weightQ s n t * difference ε B D s t) =ᵐ[spectrum]
      fun _ => (0 : ℝ) := by
    filter_upwards [ae_spectrum] with t ht
    rw [heq t ht, mul_zero]
  rw [← sub_eq_zero, higher_defect h h' hp hp' hs hn hfull hcorr, hreal,
    integral_congr_ae hzero, integral_zero, mul_zero, mul_zero, add_zero]

/-- The majorant interval may have nonzero seed absorption. -/
theorem higher_disk (h : Amplitude p A B) (h' : Amplitude p C D)
    (hp : 0 ≤ p) (hp' : p < 2) (hs : 4 < s) (hn : 2 ≤ n)
    (hfull : Inversion (ε • B + D) s n) (hcorr : Inversion D s n)
    (he : 0 ≤ ε) (hseed : 0 ≤ (partialWave B n s).im)
    (hle : ∀ t : ℝ, 4 < t → 0 ≤ difference ε B D s t) :
    ‖partialWave (ε • B + D) n s‖ ^ 2 ≤ (partialWave (ε • B + D) n s).im := by
  rw [← sub_nonneg, higher_defect h h' hp hp' hs hn hfull hcorr]
  refine add_nonneg (mul_nonneg he hseed) (mul_nonneg (projectionFactor_pos hs).le
    (integral_nonneg_of_ae ?_))
  filter_upwards [ae_spectrum] with t ht
  exact mul_nonneg (weightQ_pos hs (by linarith : 0 < t) n).le (hle _ ht)

end Froissart

end

section

/-!
# Conditional assembly for a single coupling

The compact estimates may deteriorate with the endpoint. The large-energy
threshold is chosen uniformly over the preliminary coupling interval. Only
then is the coupling restricted using the estimates on that fixed compact set.
All wave conditions refer to the indicated traces, never to free sequences.
-/

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open Set Filter Real
open scoped Topology

namespace Froissart

abbrev Trace := Bank → Point → ℂ

/-- Data needed from the elastic fixed point, up to H = 17.5. -/
structure LowInput (B D : Trace) (ε : ℝ) : Prop where
  /-- The solved scalar equation with the prescribed seed absorption. -/
  scalar : ∀ s ∈ Ioc (4:ℝ) (35/2), (partialWave (ε • B + D) 0 s).im -
    ‖partialWave (ε • B + D) 0 s‖ ^ 2 = ε * (partialWave B 0 s).im
  /-- The two dispersive inversions use the actual t jumps. -/
  dispersion : ∀ s ∈ Ioc (4:ℝ) (35/2), ∀ n : ℕ, Even n → 2 ≤ n →
    Inversion (ε • B + D) s n ∧ Inversion D s n
  /-- The fixed point on the elastic band and the extension on the majorant band. -/
  matched : ∀ s ∈ Ioc (4:ℝ) 17, ∀ t : ℝ, 4 < t → difference ε B D s t = 0
  dominates : ∀ s ∈ Ioc (17:ℝ) (35/2), ∀ t : ℝ, 4 < t → 0 ≤ difference ε B D s t

/-- The seed is real through the delayed threshold. Only its absorption and its
uniform quadratic margin away from the delayed threshold enter the assembly. -/
structure SeedInput (B : Trace) (K : ℝ) : Prop where
  real : ∀ s ∈ Ioc (4:ℝ) 17, ∀ n : ℕ, Even n → (partialWave B n s).im = 0
  positive : ∀ s : ℝ, 17 < s → ∀ n : ℕ, Even n → 0 ≤ (partialWave B n s).im
  sector : ∀ s : ℝ, 35/2 < s → ∀ n : ℕ, Even n →
    ‖partialWave B n s‖ ^ 2 ≤ K * (partialWave B n s).im

/-- Signed errors are allowed on compact energy intervals. For a given S the
constant must be independent of both the spin and the sufficiently small coupling. -/
def CompactInput (B : Trace) (D : ℝ → Trace) : Prop :=
  ∀ S : ℝ, 22 ≤ S → ∃ L : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ s ∈ Ioc (35/2 : ℝ) S, ∀ n : ℕ, Even n →
      4 * ‖partialWave (D ε) n s‖ ^ 2 ≤ (partialWave (D ε) n s).im +
        L * ε^2 * (partialWave B n s).im

/-- A uniform integrated estimate and high-spin absorption floor. -/
structure TailInput (D : Trace) (ε s C M c N a : ℝ) : Prop where
  mass : contourMass D s (ellipseScale s Rate.τ) ≤ C * ε^2 * log s ^ M * s ^ Rate.p Rate.τ
  floor : ∀ l : ℕ, Even l →
    c * ε^2 * log s ^ N * s ^ (-Rate.κ * Rate.φ Rate.b) *
      exp (-((l : ℝ) + a * √(s * log s) + 1) * Rate.α s Rate.b') ≤ (partialWave D l s).im

variable {p K R C M c N a : ℝ} {A : Point → ℂ} {B : Trace}
  {F : ℝ → Point → ℂ} {D : ℝ → Trace}

theorem weighted_disk {ε L : ℝ} {z w : ℂ} (he : 0 ≤ ε) (hk : ε*(4*K+L) ≤ 1)
    (hz : 0 ≤ z.im) (hseed : ‖z‖^2 ≤ K*z.im)
    (hrem : 4*‖w‖^2 ≤ w.im + L * ε^2 * z.im) :
    ‖(ε : ℂ)*z+w‖^2 ≤ ((ε : ℂ)*z+w).im := by
  have ht : 2 * ‖(ε:ℂ)*z+w‖^2 ≤ 4 * ‖(ε:ℂ)*z‖^2 + 4 * ‖w‖^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((ε:ℂ)*z) w) 2
    nlinarith [sq_nonneg (‖(ε:ℂ)*z‖ - ‖w‖)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he, mul_pow] at ht
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  linarith only [ht, hrem, sq_nonneg ‖(ε:ℂ)*z+w‖,
    mul_le_mul_of_nonneg_left hseed (sq_nonneg ε),
    mul_le_mul_of_nonneg_right hk (mul_nonneg he hz)]

/-- A full low-band proof with the S wave separated. -/
theorem LowInput.low_waves {A' : Point → ℂ} {B' : Trace} {ε : ℝ}
    (hl : LowInput B B' ε) (he : 0 < ε) (hp : 0 ≤ p) (hp' : p < 2)
    (h : Amplitude p A B) (h' : Amplitude p A' B') (hseed : SeedInput B K) :
    (∀ n : ℕ, Even n → ∀ s : ℝ, 4 < s → s ≤ 17 →
      (partialWave (ε • B + B') n s).im = ‖partialWave (ε • B + B') n s‖^2) ∧
    (∀ n : ℕ, Even n → ∀ s : ℝ, 17 < s → s ≤ 35/2 →
      ‖partialWave (ε • B + B') n s‖^2 ≤ (partialWave (ε • B + B') n s).im) := by
  have htwo {n : ℕ} (hn : Even n) (hn' : n ≠ 0) : 2 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    omega
  constructor
  · intro n hn s hs hs'
    have h0 := hseed.real s ⟨hs,hs'⟩ n hn
    by_cases hz : n = 0
    · subst n
      rw [← sub_eq_zero, hl.scalar s ⟨hs,by linarith⟩, h0, mul_zero]
    have hn' := htwo hn hz
    obtain ⟨hf,hc⟩ := hl.dispersion s ⟨hs,by linarith⟩ n hn hn'
    exact higher_elastic h h' hp hp' hs hn' hf hc h0 (hl.matched s ⟨hs,hs'⟩)
  · intro n hn s hs hs'
    have hs₄ : 4 < s := by linarith
    have h0 := hseed.positive s hs n hn
    by_cases hz : n = 0
    · subst n
      rw [← sub_nonneg, hl.scalar s ⟨hs₄,hs'⟩]
      exact mul_nonneg he.le h0
    have hn' := htwo hn hz
    obtain ⟨hf,hc⟩ := hl.dispersion s ⟨hs₄,hs'⟩ n hn hn'
    exact higher_disk h h' hp hp' hs₄ hn' hf hc he.le h0 (hl.dominates s ⟨hs,hs'⟩)

/-- The uniform large-energy onset is independent of the final small coupling
and of the spin. No separate forward bound is needed. -/
theorem large_energy (hc : 0 < c)
    (htail : ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Ioc 0 R, TailInput (D ε) ε s C M c N a) :
    ∃ S : ℝ, 22 ≤ S ∧ ∀ s ≥ S, ∀ ε ∈ Ioc 0 R, ∀ {F' : Point → ℂ},
      Amplitude p F' (D ε) → ∀ n : ℕ, Even n →
        ‖partialWave (D ε) n s‖ ^ 2 ≤ (partialWave (D ε) n s).im / 4 := by
  have hh := Rate.uniform_fixed (2*C) R (M+1) N a hc
  obtain ⟨S, h⟩ := eventually_atTop.1 ((eventually_ge_atTop (22:ℝ)).and (htail.and hh))
  refine ⟨S, (h S le_rfl).1, ?_⟩
  intro s hs ε hε F' hF n hn
  have hs₀ : 16 ≤ s := by linarith [(h s hs).1]
  have hs₁ : 0 < s := by linarith
  have hlog := Real.log_pos (show 1 < s by linarith)
  have hraw := (h s hs).2.1 ε hε
  refine (h s hs).2.2 ε ⟨hε.1.le,hε.2⟩ n _ ?_ (hraw.floor n hn)
  have hu := partialWave_le_integrated hF.boundary hF.holomorphic hs₀
    (show 1 ≤ Rate.τ by norm_num [Rate.τ]) (by norm_num [Rate.τ]) n
  refine hu.trans ((mul_le_mul_of_nonneg_left hraw.mass (by positivity)).trans_eq ?_)
  rw [Real.rpow_add_one hlog.ne', Real.rpow_sub_one hs₁.ne']
  unfold Rate.α
  ring

/-- The order of parameter selection is part of the conclusion. -/
theorem eventually_admissible (hp : 0 ≤ p) (hp' : p < 2) (hR : 0 < R) (hc : 0 < c)
    (h : Amplitude p A B) (hseed : SeedInput B K)
    (hf : ∀ᶠ ε : ℝ in 𝓝[>] 0, Amplitude p (F ε) (D ε) ∧ LowInput B (D ε) ε)
    (hcompact : CompactInput B D)
    (htail : ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Ioc 0 R, TailInput (D ε) ε s C M c N a) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Admissible (ε • A + F ε) (ε • B + D ε) := by
  obtain ⟨S, hS, hhigh⟩ := large_energy (p := p) hc htail
  obtain ⟨L, hL⟩ := hcompact S hS
  have hsmall (b : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε*b ≤ 1 := by
    have hzero : Tendsto (fun ε : ℝ => ε*b) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const b
    exact hzero.eventually (Iic_mem_nhds zero_lt_one)
  have heR : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 R :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hR))
  filter_upwards [hf, hL, heR, hsmall (4*K+L), hsmall (4*K)] with ε hf' hm he h₁ h₂
  obtain ⟨hF,hl⟩ := hf'
  obtain ⟨hel,hmaj⟩ := hl.low_waves he.1 hp hp' h hF hseed
  apply ((h.smul ε).add hF).admissible (T := 17) (by norm_num) hel
  intro n hn s hs
  by_cases hsH : s ≤ 35/2
  · exact hmaj n hn s hs hsH
  rw [partialWave_scale_add h.boundary hF.boundary ε n (by linarith : 4 ≤ s)]
  have hz := hseed.positive s hs n hn
  have hb := hseed.sector s (lt_of_not_ge hsH) n hn
  rcases le_total s S with hss|hss
  · exact weighted_disk he.1.le h₁ hz hb (hm s ⟨lt_of_not_ge hsH,hss⟩ n hn)
  · have hw := hhigh s hss ε he hF n hn
    exact disk_add (disk_scale (K := K) he.1.le (by linarith only [h₂]) hz hb) hw

/-- **Conditional** assembly to the exact conclusion. No instance of the hypotheses is asserted. -/
theorem exists_of_estimates (hp : 0 ≤ p) (hp' : p < 2) (hR : 0 < R) (hc : 0 < c)
    (h : Amplitude p A B) (hseed : SeedInput B K)
    {cB : ℝ} (hcB : 0 < cB)
    (hl : Tendsto (fun s => crossSection B s / (Real.log s)^2) atTop (𝓝 cB))
    (hf : ∀ᶠ ε : ℝ in 𝓝[>] 0, Amplitude p (F ε) (D ε) ∧ LowInput B (D ε) ε)
    (hcompact : CompactInput B D)
    (htail : ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Ioc 0 R, TailInput (D ε) ε s C M c N a) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  have heR : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 R :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hR))
  have had := eventually_admissible hp hp' hR hc h hseed hf hcompact htail
  obtain ⟨ε, he, hreg, hadm⟩ := (heR.and (hf.and had)).exists
  refine ⟨_, _, hadm, tail_of_limit _ (mul_pos he.1 hcB) ?_⟩
  exact forward_limit_of_mass hreg.1.boundary hreg.1.holomorphic
    (C := C*ε^2) (M := M) ε hl (htail.mono fun s hs => (hs ε he).mass)

end Froissart

end
