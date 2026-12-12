module

public import Froissart.BoundarySeed
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unshifted logarithm with branch points 20 and 21

The two square roots are evaluated on the requested lip before applying
the principal logarithm. Their half-sum stays in the closed right half-plane
at distance at least 1/2 from zero. Its square differs from -z by at most 21.
All bounds include the two branch points.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Real Topology ComplexOrder
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedLog

open Background (root root_sq root_re root_side root_holder root_below)

variable {z w : ℂ} {b : Bool} {x : ℝ}

/-- The argument of the principal logarithm. -/
def logArg (b : Bool) (z : ℂ) : ℂ := (root 21 b z + root 20 b z) / 2

/-- Upper lip on true, lower lip on false, with the same analytic value
on the complement of the delayed cut. -/
def L (b : Bool) (z : ℂ) : ℂ :=
  2 * Complex.log ((root 21 b z + root 20 b z) / 2)

theorem L_eq (b : Bool) (z : ℂ) : L b z = 2 * Complex.log (logArg b z) := rfl

private theorem root_slit {T : ℝ} (hT : 20 ≤ T) (hz : z.re < 20 ∨ z.im ≠ 0) :
    (T : ℂ) - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    zero_sub, neg_ne_zero]
  exact hz.imp (fun h => sub_pos.mpr (h.trans_le hT)) id

private theorem root_off {T : ℝ} (hT : 20 ≤ T) (b : Bool) (hz : z.re < 20 ∨ z.im ≠ 0) :
    root T b z = root T false z := by
  have he : Complex.sqrt (T - star z) = star (Complex.sqrt (T - z)) := by
    simpa [Complex.sqrt, map_ofNat] using
      Complex.conj_cpow ((T : ℂ) - z) 2⁻¹ (Complex.slitPlane_arg_ne_pi (root_slit hT hz))
  cases b
  · rfl
  · simp only [root, Bool.false_eq_true, ite_false, ite_true, he, star_star]

theorem logArg_off (b : Bool) (hz : z.re < 20 ∨ z.im ≠ 0) :
    logArg b z = logArg false z := by
  rw [logArg, logArg, root_off (by norm_num : (20 : ℝ) ≤ 21) b hz, root_off le_rfl b hz]

theorem L_off (b : Bool) (hz : z.re < 20 ∨ z.im ≠ 0) : L b z = L false z := by
  rw [L_eq, L_eq, logArg_off b hz]

theorem logArg_ge (b : Bool) (z : ℂ) : 1 / 2 ≤ ‖logArg b z‖ := by
  have he : logArg b z = logArg (chartSign b z) z := by
    by_cases hi : z.im = 0
    · rw [chartSign_of_onSide (show OnSide b z by cases b <;> simp [OnSide, hi])]
    · exact (logArg_off b (.inr hi)).trans (logArg_off _ (.inr hi)).symm
  rw [he, logArg, norm_div, Complex.norm_two]
  exact div_le_div_of_nonneg_right (Background.root_sum_ge
    (by norm_num : (1 : ℝ) ≤ 21 - 20) (onSide_chartSign b z)) (by norm_num)

theorem logArg_pos (b : Bool) (z : ℂ) : 0 < ‖logArg b z‖ :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (logArg_ge b z)

theorem logArg_re (b : Bool) (z : ℂ) : 0 ≤ (logArg b z).re := by
  rw [logArg, Complex.div_ofNat_re, Complex.add_re]
  exact div_nonneg (add_nonneg (root_re 21 b z) (root_re 20 b z)) (by norm_num)

theorem logArg_side (hz : OnSide b z) : OnSide (!b) (logArg b z) := by
  have h₁ := root_side 21 hz
  have h₂ := root_side 20 hz
  cases b <;> simp [logArg, OnSide] at h₁ h₂ ⊢ <;> linarith

private theorem right_slit (hr : 0 ≤ z.re) (hn : 0 < ‖z‖) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hr.eq_or_lt with he | h
  · exact Or.inr fun hi => (norm_pos_iff.mp hn) (Complex.ext he.symm hi)
  · exact Or.inl h

theorem logArg_slit (b : Bool) (z : ℂ) : logArg b z ∈ Complex.slitPlane :=
  right_slit (logArg_re b z) (logArg_pos b z)

theorem L_diff (hz : z.re < 20 ∨ z.im ≠ 0) : DifferentiableAt ℂ (L false) z := by
  have hr (T : ℝ) (hT : 20 ≤ T) : DifferentiableAt ℂ (root T false) z :=
    (Complex.differentiableAt_sqrt (root_slit hT hz)).comp z
      (show DifferentiableAt ℂ (fun w : ℂ => (T : ℂ) - w) z by fun_prop)
  have hd : DifferentiableAt ℂ (logArg false) z :=
    ((hr 21 (by norm_num)).add (hr 20 le_rfl)).div_const 2
  exact (hd.clog (logArg_slit false z)).const_mul 2

theorem L_analytic (hz : z.re < 20 ∨ z.im ≠ 0) : AnalyticAt ℂ (L false) z := by
  have hs : IsOpen {w : ℂ | w.re < 20 ∨ w.im ≠ 0} :=
    (isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((hs.eventually_mem hz).mono fun _ hw => L_diff hw)

theorem logArg_star (b : Bool) (z : ℂ) : logArg (!b) (star z) = star (logArg b z) := by
  cases b <;> simp [logArg, root, star_div₀, star_add]

theorem L_star (b : Bool) (z : ℂ) : L (!b) (star z) = star (L b z) := by
  have hl : Complex.log (star (logArg b z)) = star (Complex.log (logArg b z)) :=
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (logArg_slit b z))
  rw [L_eq, L_eq, logArg_star, hl, star_mul]
  simp [mul_comm]

theorem L_star_off (hz : z.re < 20 ∨ z.im ≠ 0) : L false (star z) = star (L false z) := by
  have hz' : (star z).re < 20 ∨ (star z).im ≠ 0 := by simpa using hz
  exact (L_off true hz').symm.trans (L_star false z)

theorem L_re (b : Bool) (z : ℂ) : (L b z).re = Real.log (‖logArg b z‖ ^ 2) := by
  rw [L_eq, two_mul, Complex.add_re, Complex.log_re, Real.log_pow]
  norm_num [two_mul]

theorem L_im (b : Bool) (z : ℂ) : (L b z).im = 2 * Complex.arg (logArg b z) := by
  rw [L_eq, two_mul, Complex.add_im, Complex.log_im, two_mul]

theorem L_im_le (b : Bool) (z : ℂ) : |(L b z).im| ≤ π := by
  rw [L_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Complex.abs_arg_le_pi_div_two_iff.mpr (logArg_re b z)]

theorem L_im_lower_nonneg (hz : z.im ≤ 0) : 0 ≤ (L false z).im := by
  rw [L_im]
  exact mul_nonneg (by norm_num)
    (Complex.arg_nonneg_iff.mpr (logArg_side (b := false) hz))

theorem L_im_upper_nonpos (hz : 0 ≤ z.im) : (L true z).im ≤ 0 := by
  have hh := L_im_lower_nonneg (z := star z) (by simpa using hz)
  rw [show L false (star z) = star (L true z) from L_star true z] at hh
  simpa using hh

theorem L_below (b : Bool) (hx : x ≤ 20) :
    L b x = ((2 * Real.log ((Real.sqrt (21 - x) + Real.sqrt (20 - x)) / 2) : ℝ) : ℂ) := by
  have h : 0 ≤ (Real.sqrt (21 - x) + Real.sqrt (20 - x)) / 2 := by positivity
  rw [L, root_below (show x ≤ 21 by linarith) b, root_below hx b,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_log h, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_ofNat]

theorem L_im_below (b : Bool) (hx : x ≤ 20) : (L b x).im = 0 := by
  rw [L_below b hx, Complex.ofReal_im]

private theorem root_above {T : ℝ} (hx : T ≤ x) :
    root T true x = -(Complex.I * Real.sqrt (x - T)) := by
  have hn := Complex.zero_le_real.mpr (sub_nonneg.mpr hx)
  have he : Complex.sqrt ((T : ℂ) - x) = Complex.I * Real.sqrt (x - T) := by
    rw [show (T : ℂ) - x = -((x - T : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_neg_of_nonneg hn, Complex.sqrt_of_nonneg hn, Complex.ofReal_re]
  simp [root, he, mul_comm]

theorem L_im_above (hx : 21 ≤ x) : (L true x).im = -π := by
  have ha : Complex.arg (logArg true x) = -(π / 2) := by
    apply Complex.arg_eq_neg_pi_div_two_iff.mpr
    have hp := Real.sqrt_pos.mpr (show 0 < x - 20 by linarith)
    simp [logArg, root_above hx, root_above (show 20 ≤ x by linarith)]
    linarith [Real.sqrt_nonneg (21 - x), Real.sqrt_nonneg (x - 21)]
  rw [L_im, ha]
  ring

theorem L_im_above_lower (hx : 21 ≤ x) : (L false x).im = π := by
  have he : L false x = star (L true x) := by simpa using L_star true x
  rw [he]
  simp [L_im_above hx]

/-! ## Uniform continuity on either closed side -/

/-- Signed height of the quadrant that contains the two roots. -/
private def slope (b : Bool) : ℝ := if b then -1 else 1

/-- This convex set contains the half-sums and excludes an open disk at zero.
The logarithm has a common derivative bound along all its segments. -/
private def wedge (b : Bool) : Set ℂ :=
  {u | 0 ≤ u.re ∧ 1 / 2 ≤ u.re + slope b * u.im}

private theorem wedge_convex (b : Bool) : Convex ℝ (wedge b) := by
  intro u hu v hv a c ha hc hs
  simp only [wedge, mem_setOf_eq, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at hu hv ⊢
  refine ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hc hv.1), ?_⟩
  linarith only [hs, mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hc]

private theorem wedge_norm (hz : z ∈ wedge b) : 1 / 4 ≤ ‖z‖ := by
  have him : slope b * z.im ≤ ‖z‖ := by
    have hh := abs_le.mp (Complex.abs_im_le_norm z)
    cases b <;> simp [slope] <;> linarith [hh.1, hh.2]
  linarith only [him, hz.2, Complex.re_le_norm z]

private theorem logArg_mem (hz : OnSide b z) : logArg b z ∈ wedge b := by
  refine ⟨logArg_re b z, ?_⟩
  have him : slope b * (logArg b z).im = |(logArg b z).im| := by
    have hs := logArg_side hz
    cases b
    · rw [abs_of_nonneg (show 0 ≤ (logArg false z).im from hs)]
      simp [slope]
    · rw [abs_of_nonpos (show (logArg true z).im ≤ 0 from hs)]
      simp [slope]
  have h := (logArg_ge b z).trans (Complex.norm_le_abs_re_add_abs_im _)
  rw [abs_of_nonneg (logArg_re b z), ← him] at h
  exact h

private theorem log_dist_le (hz : z ∈ wedge b) (hw : w ∈ wedge b) :
    dist (Complex.log z) (Complex.log w) ≤ 4 * dist z w := by
  have hp : ∀ u ∈ wedge b, 0 < ‖u‖ :=
    fun _ hu => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (wedge_norm hu)
  have hd : ∀ u ∈ wedge b, HasDerivWithinAt Complex.log u⁻¹ (wedge b) u :=
    fun u hu => (Complex.hasDerivAt_log (right_slit hu.1 (hp u hu))).hasDerivWithinAt
  have hb : ∀ u ∈ wedge b, ‖u⁻¹‖ ≤ 4 := by
    intro u hu
    rw [norm_inv, ← one_div, div_le_iff₀ (hp u hu)]
    linarith only [wedge_norm hu]
  rw [dist_eq_norm, dist_eq_norm]
  exact (wedge_convex b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u : ℂ => u⁻¹) hd hb hw hz

theorem logArg_holder (hz : OnSide b z) (hw : OnSide b w) :
    dist (logArg b z) (logArg b w) ≤ dist z w ^ ((1 : ℝ) / 2) := by
  rw [logArg, logArg, dist_eq_norm, div_sub_div_same, norm_div, Complex.norm_two,
    ← dist_eq_norm, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (root_holder 21 hz hw) (root_holder 20 hz hw))

theorem L_holder (hz : OnSide b z) (hw : OnSide b w) :
    dist (L b z) (L b w) ≤ 8 * dist z w ^ ((1 : ℝ) / 2) := by
  rw [L_eq, L_eq, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_two, ← dist_eq_norm]
  linarith only [log_dist_le (logArg_mem hz) (logArg_mem hw), logArg_holder hz hw]

theorem L_compactHolder (b : Bool) : CompactHolder (1 / 2) {z | OnSide b z} (L b) :=
  CompactHolder.of_bound (by norm_num : (0 : ℝ) ≤ 8) (fun _ hz _ hw => L_holder hz hw)

/-! ## A bounded remainder after squaring -/

theorem root_diff_le_one (b : Bool) (z : ℂ) : ‖root 21 b z - root 20 b z‖ ≤ 1 := by
  have h := logArg_ge b z
  rw [logArg, norm_div, Complex.norm_two] at h
  have hs : 1 ≤ ‖root 21 b z + root 20 b z‖ := by linarith
  have he := Background.root_product 21 20 b z
  rw [← Complex.ofReal_sub, show (21 : ℝ) - 20 = 1 by norm_num, Complex.ofReal_one] at he
  have hp := congrArg norm he
  rw [norm_mul, norm_one] at hp
  exact (le_mul_of_one_le_left (norm_nonneg _) hs).trans_eq hp

theorem logArg_sq (b : Bool) (z : ℂ) :
    logArg b z ^ 2 + z = 41 / 2 - (root 21 b z - root 20 b z) ^ 2 / 4 := by
  rw [logArg]
  calc
    _ = (root 21 b z ^ 2 + root 20 b z ^ 2) / 2 + z -
        (root 21 b z - root 20 b z) ^ 2 / 4 := by ring
    _ = _ := by rw [root_sq, root_sq, Complex.ofReal_ofNat, Complex.ofReal_ofNat]; ring

theorem logArg_sq_bound (b : Bool) (z : ℂ) : ‖logArg b z ^ 2 + z‖ ≤ 21 := by
  rw [logArg_sq]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div, norm_pow, Complex.norm_ofNat]
  linarith only [pow_le_one₀ (norm_nonneg _) (root_diff_le_one b z) (n := 2)]

/-- This estimate is uniform even when the bank is allowed to vary. -/
theorem logArg_norm_sq (b : Bool) (z : ℂ) : |‖logArg b z‖ ^ 2 - ‖z‖| ≤ 21 := by
  have h := abs_norm_sub_norm_le (logArg b z ^ 2) (-z)
  rw [norm_pow, norm_neg, sub_neg_eq_add] at h
  exact h.trans (logArg_sq_bound b z)

theorem L_re_bound (b : Bool) (z : ℂ) :
    |(L b z).re - Real.log (1 + ‖z‖)| ≤ Real.log 100 := by
  have hu := abs_le.mp (logArg_norm_sq b z)
  have hn : 1 / 4 ≤ ‖logArg b z‖ ^ 2 := by nlinarith only [logArg_ge b z]
  have hp : 0 < ‖logArg b z‖ ^ 2 := by linarith
  have hq : 0 < 1 + ‖z‖ := by positivity
  have h₁ := Real.log_le_log hp (show ‖logArg b z‖ ^ 2 ≤ 100 * (1 + ‖z‖) by
    linarith only [hu.2, norm_nonneg z])
  have h₂ := Real.log_le_log hq (show 1 + ‖z‖ ≤ 100 * ‖logArg b z‖ ^ 2 by
    linarith only [hu.1, hn])
  rw [Real.log_mul (by norm_num) hq.ne'] at h₁
  rw [Real.log_mul (by norm_num) hp.ne'] at h₂
  rw [L_re, abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem L_norm_le (b : Bool) (z : ℂ) :
    ‖L b z‖ ≤ Real.log (1 + ‖z‖) + (Real.log 100 + π) := by
  have h := abs_add_le ((L b z).re - Real.log (1 + ‖z‖)) (Real.log (1 + ‖z‖))
  rw [sub_add_cancel, abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg z)))] at h
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith only [h, L_re_bound b z, L_im_le b z])

theorem L_growth {η : ℝ} (hη : 0 < η) (b : Bool) (z : ℂ) :
    ‖L b z‖ ≤ (η⁻¹ + (Real.log 100 + π)) * (1 + ‖z‖) ^ η := by
  refine (L_norm_le b z).trans ?_
  rw [add_mul, inv_mul_eq_div]
  exact add_le_add (Real.log_le_rpow_div (by positivity) hη)
    (le_mul_of_one_le_right (add_nonneg (Real.log_nonneg (by norm_num)) Real.pi_pos.le)
      (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg z)) hη.le))

/-- Any strictly positive polynomial exponent is available for the Atlas slit.
The delayed domain of analyticity is recorded separately in L_analytic. -/
theorem L_block {η : ℝ} (hη : 0 < η) : SlitBlock η (L false) L := by
  have hoff (z : ℂ) (hz : ¬ OnCut z) : z.re < 20 ∨ z.im ≠ 0 := by
    by_cases hi : z.im = 0
    · exact Or.inl ((lt_of_not_ge fun h => hz ⟨hi, h⟩).trans (by norm_num))
    · exact Or.inr hi
  refine ⟨fun z hz => (L_diff (hoff z hz)).differentiableWithinAt,
    fun z hz => L_star_off (hoff z hz), ⟨η⁻¹ + (Real.log 100 + π), ?_,
      fun z _ => L_growth hη false z⟩,
    fun b z hz => L_off b (hoff z hz), 1 / 2, by norm_num, L_compactHolder⟩
  exact add_nonneg (inv_nonneg.mpr hη.le)
    (add_nonneg (Real.log_nonneg (by norm_num)) Real.pi_pos.le)

end Froissart.SeedLog
