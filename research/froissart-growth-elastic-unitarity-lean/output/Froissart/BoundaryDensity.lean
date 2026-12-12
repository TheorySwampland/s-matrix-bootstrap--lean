module

public import Froissart.BoundaryPair
public import Froissart.BoundaryParametric
public import Froissart.CauchyBank
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reciprocal-energy density and its Cauchy transform

Write x = 1/y and f(x) = x² E(1/x). The twice-subtracted integral has a compact
density but its left endpoint is x = 0. The two values of the Cauchy transform
there both equal the ordinary integral, by the Hölder estimate and f(0) = 0.
-/

@[expose] public section

noncomputable section

namespace Froissart.Reconstruction

open Set Filter Metric MeasureTheory Froissart.Cauchy
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

/-- The high-energy support is contained in the allowed cut [4,∞). -/
structure Density (f : ℝ → ℂ) (μ C : ℝ) : Prop extends Regular f μ C where
  supported : Function.support f ⊆ Ioc 0 (1 / 4)

/-- A fixed integrable majorant for the unsubtracted Cauchy integral at zero. -/
def majorant (μ C x : ℝ) : ℝ := 2 * C * envelope μ x

theorem majorant_nonneg (μ : ℝ) {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    0 ≤ majorant μ C x :=
  mul_nonneg (by positivity) (envelope_nonneg _ _)

theorem majorant_integrable {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 1) (C : ℝ) :
    Integrable (majorant μ C) :=
  (integrable_envelope hμ hμ').const_mul _

theorem onCut_inv_of_support {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) :
    OnCut (x : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv]
  refine ⟨rfl, ?_⟩
  rw [Complex.ofReal_re, ← one_div, le_div_iff₀ hx.1]
  linarith [hx.2]

theorem sub_ne_zero_of_support {x : ℝ} {s : ℂ} (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (hs : ¬ OnCut s) : 1 - x * s ≠ 0 := by
  intro h
  have hx₀ : x ≠ 0 := by
    intro hx'
    simp [hx'] at h
  have he : s = (x : ℂ)⁻¹ := by
    rw [← one_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hx₀), mul_comm]
    exact (sub_eq_zero.mp h).symm
  rw [he] at hs
  exact hs (onCut_inv_of_support ⟨lt_of_le_of_ne hx.1 hx₀.symm, hx.2⟩)

variable {f : ℝ → ℂ} {μ C : ℝ}

namespace Density

theorem vanish (h : Density f μ C) {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) (1 / 4)) :
    f x = 0 := by
  by_contra hf
  exact hx (h.supported hf)

theorem zero (h : Density f μ C) : f 0 = 0 := h.vanish (by simp)

theorem tsupport_le (h : Density f μ C) : tsupport f ⊆ Icc 0 (1 / 4) :=
  closure_minimal (h.supported.trans Ioc_subset_Icc_self) isClosed_Icc

theorem compact (h : Density f μ C) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h.supported.trans Ioc_subset_Icc_self)

theorem norm_le (h : Density f μ C) (x : ℝ) : ‖f x‖ ≤ C * |x| ^ μ := by
  simpa only [h.zero, dist_zero_right, Real.norm_eq_abs] using h.holder x 0

/-- A left-half-plane estimate including the endpoint itself. -/
theorem norm_kernel_mul_le (h : Density f μ C) {z : ℂ} (hz : z.re ≤ 0) (x : ℝ) :
    ‖kernel z x * f x‖ ≤ majorant μ C x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) (1 / 4)
  · have hx₀ := hx.1
    have hC := h.nonneg
    have hden : x ≤ ‖(x : ℂ) - z‖ :=
      le_trans (by linarith [le_abs_self (x - z.re)] : x ≤ |x - z.re|) (horizontal_le z x)
    rw [norm_mul, kernel, norm_inv]
    refine (mul_le_mul (inv_anti₀ hx₀ hden) (h.norm_le x) (norm_nonneg _) (by positivity)).trans ?_
    rw [majorant, envelope, abs_of_pos hx₀, Real.rpow_sub_one hx₀.ne' μ,
      ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + x)]
    calc
      _ ≤ x⁻¹ * (C * x ^ μ) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
      _ = _ := by ring
  · rw [h.vanish hx, mul_zero, norm_zero]
    exact majorant_nonneg _ h.nonneg _

theorem integrable_zero (h : Density f μ C) :
    Integrable (fun x ↦ kernel 0 x * f x) :=
  (majorant_integrable h.pos h.lt_one C).mono'
    ((kernel_measurable 0).aestronglyMeasurable.mul h.integral.aestronglyMeasurable)
    (ae_of_all _ (h.norm_kernel_mul_le le_rfl))

theorem integrable_off (h : Density f μ C) {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' tsupport f) :
    Integrable (fun x ↦ kernel z x * f x) := by
  have ho := (h.compact.isCompact.image Complex.continuous_ofReal).isClosed.isOpen_compl
  obtain ⟨r, hr, hsep⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  refine integrable_of_dist h.integral hr (fun x hx ↦ le_of_not_gt fun hx' ↦ ?_)
  apply hsep (show (x : ℂ) ∈ ball z r by rwa [mem_ball, dist_eq_norm])
  exact ⟨x, subset_tsupport f hx, rfl⟩

/-- A reciprocal of a nonzero uncut energy lies off the compressed support. -/
theorem inv_off (h : Density f μ C) {s : ℂ} (hs : ¬ OnCut s) (hne : s ≠ 0) :
    s⁻¹ ∉ ((↑) : ℝ → ℂ) '' tsupport f := by
  rintro ⟨x, hx, he⟩
  apply sub_ne_zero_of_support (h.tsupport_le hx) hs
  rw [he, inv_mul_cancel₀ hne, sub_self]

/-- Both banks coincide with the ordinary integral at the compressed endpoint.
Along the negative real axis no singularity is present. -/
theorem bank_zero (h : Density f μ C) (b : Bool) : bank f b 0 = transform f 0 := by
  let g : ℝ → ℂ := fun r ↦ -(r : ℂ)
  have hg₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [g] using ((show Continuous g by unfold g; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hside : OnSide b 0 := side_of_real b rfl
  have hcont : ContinuousOn (bank f b) {z | OnSide b z} :=
    (CompactHolder.of_bound (mul_nonneg (factor_nonneg _) h.nonneg)
      (s := {z | OnSide b z}) (h.toRegular.bank_holder b)).continuousOn h.pos
  have hlim : Tendsto (fun r ↦ transform f (g r)) (𝓝[>] 0) (𝓝 (bank f b 0)) := by
    refine ((hcont 0 hside).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg₀, ?_⟩)).congr' ?_
    · exact Eventually.of_forall fun r ↦ side_of_real _ (by simp [g])
    · filter_upwards [self_mem_nhdsWithin] with r hr
      apply bank_off h.integral h.compact b
      rintro ⟨x, hx, he⟩
      have ht := congrArg Complex.re he
      simp [g] at ht
      exact (not_lt_of_ge (h.tsupport_le hx).1) (by linarith [show 0 < r from hr])
  refine tendsto_nhds_unique hlim ?_
  change Tendsto (fun r ↦ ∫ x, kernel (g r) x * f x) (𝓝[>] 0)
    (𝓝 (∫ x, kernel 0 x * f x))
  refine tendsto_integral_filter_of_dominated_convergence (majorant μ C)
    (Eventually.of_forall fun r ↦
      (kernel_measurable _).aestronglyMeasurable.mul h.integral.aestronglyMeasurable)
    ?_ (majorant_integrable h.pos h.lt_one C) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ae_of_all _ (h.norm_kernel_mul_le (by simpa [g] using (show 0 < r from hr).le))
  · refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx, h.zero]
    · exact ((tendsto_const_nhds.sub hg₀).inv₀
        (show (x : ℂ) - 0 ≠ 0 by simp [hx])).mul_const _

end Density

/-- Image of the upper energy lip is the lower reciprocal lip, including real arguments. -/
theorem side_inv {b : Bool} {z : ℂ} (hz : OnSide b z) : OnSide (!b) z⁻¹ := by
  cases b
  · change 0 ≤ (z⁻¹).im
    rw [Complex.inv_im]
    exact div_nonneg (neg_nonneg.mpr hz) (Complex.normSq_nonneg _)
  · change (z⁻¹).im ≤ 0
    rw [Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (Complex.normSq_nonneg _)

/-- Unnormalized twice-subtracted Cauchy transform. The external factor 1/π
is kept separate. -/
def twice (f : ℝ → ℂ) (s : ℂ) : ℂ := s ^ 2 * (transform f 0 - transform f s⁻¹)

/-- Its two banks, with the reversal of the sign in the reciprocal variable. -/
def twiceBank (f : ℝ → ℂ) (b : Bool) (s : ℂ) : ℂ :=
  s ^ 2 * (bank f (!b) 0 - bank f (!b) s⁻¹)

/-- No pole meets the compressed spectral support. This can hold even for a
positive real energy on the Atlas cut if the row has delayed support. -/
def OffSpectrum (f : ℝ → ℂ) (s : ℂ) : Prop :=
  ∀ x ∈ tsupport f, 1 - (x : ℂ) * s ≠ 0

theorem Density.offSpectrum (h : Density f μ C) {s : ℂ} (hs : ¬ OnCut s) :
    OffSpectrum f s := fun _ hx ↦ sub_ne_zero_of_support (h.tsupport_le hx) hs

theorem OffSpectrum.inv_off {s : ℂ} (hs : OffSpectrum f s) (hne : s ≠ 0) :
    s⁻¹ ∉ ((↑) : ℝ → ℂ) '' tsupport f := by
  rintro ⟨x, hx, he⟩
  apply hs x hx
  rw [he, inv_mul_cancel₀ hne, sub_self]

theorem Density.agree_of_offSpectrum (h : Density f μ C) (b : Bool) {s : ℂ}
    (hs : OffSpectrum f s) : twiceBank f b s = twice f s := by
  by_cases hne : s = 0
  · simp [hne, twiceBank, twice]
  rw [twiceBank, twice, h.bank_zero, Cauchy.bank_off h.integral h.compact _ (hs.inv_off hne)]

theorem Density.agree (h : Density f μ C) (b : Bool) {s : ℂ} (hs : ¬ OnCut s) :
    twiceBank f b s = twice f s :=
  h.agree_of_offSpectrum b (h.offSpectrum hs)

/-- Exact integral in the inverse-energy variable. No continuity argument at
s = 0 is needed to obtain the formula or its holomorphic continuation there. -/
theorem Density.integral_of_offSpectrum (h : Density f μ C) {s : ℂ} (hs : OffSpectrum f s) :
    twice f s = ∫ x : ℝ, s ^ 2 * (1 - x * s)⁻¹ * (kernel 0 x * f x) := by
  by_cases hne : s = 0
  · simp [hne, twice]
  have hi := h.integrable_off (hs.inv_off hne)
  change s ^ 2 * ((∫ x, kernel 0 x * f x) - ∫ x, kernel s⁻¹ x * f x) = _
  rw [← integral_sub h.integrable_zero hi, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  by_cases hx : f x = 0
  · simp [hx]
  have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.supported hx).1.ne'
  have h1 := hs x (subset_tsupport f hx)
  have h2 : (x : ℂ) - s⁻¹ ≠ 0 := by
    intro he
    apply h1
    rw [sub_eq_zero.mp he, inv_mul_cancel₀ hne, sub_self]
  have he : (x : ℂ) - s⁻¹ = (-s⁻¹) * (1 - x * s) := by
    rw [neg_mul, mul_sub, mul_one, mul_left_comm s⁻¹, inv_mul_cancel₀ hne, mul_one, neg_sub]
  simp only [kernel, sub_zero]
  rw [← sub_mul, inv_sub_inv' h0 h2, show (x : ℂ) - s⁻¹ - x = -s⁻¹ by ring,
    he, mul_inv, mul_assoc (x : ℂ)⁻¹, ← mul_assoc (-s⁻¹),
    mul_inv_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hne)), one_mul]
  ring

theorem Density.twice_eq_integral (h : Density f μ C) {s : ℂ} (hs : ¬ OnCut s) :
    twice f s = ∫ x : ℝ, s ^ 2 * (1 - x * s)⁻¹ * (kernel 0 x * f x) :=
  h.integral_of_offSpectrum (h.offSpectrum hs)

/-- The loss relative to the growth estimate of the manuscript is harmless for
the two subtractions as every positive exponent μ gives 2 − μ < 2. -/
theorem Density.norm_twiceBank_le (h : Density f μ C) {b : Bool} {s : ℂ} (hs : OnSide b s) :
    ‖twiceBank f b s‖ ≤ factor μ * C * ‖s‖ ^ (2 - μ) := by
  by_cases hs₀ : s = 0
  · have hμ := h.lt_one
    simp [hs₀, twiceBank, Real.zero_rpow (by linarith : (2 : ℝ) - μ ≠ 0)]
  have hu := h.toRegular.bank_holder (!b) 0 (side_of_real _ rfl) s⁻¹ (side_inv hs)
  rw [dist_eq_norm, dist_zero_left, norm_inv] at hu
  rw [twiceBank, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq ?_
  rw [Real.inv_rpow (norm_nonneg _), Real.rpow_sub (norm_pos_iff.mpr hs₀),
    Real.rpow_two]
  ring

theorem Density.norm_twice_le (h : Density f μ C) {s : ℂ} (hs : ¬ OnCut s) :
    ‖twice f s‖ ≤ factor μ * C * ‖s‖ ^ (2 - μ) := by
  rcases le_total 0 s.im with hsi | hsi
  · rw [← h.agree true hs]
    exact h.norm_twiceBank_le hsi
  · rw [← h.agree false hs]
    exact h.norm_twiceBank_le hsi

/-!
## Twice-subtracted spectral reconstruction

Control the reciprocal-energy profiles uniformly in the second variable for the
growth estimate, and locally in the second variable for mixed Hölder continuity.
The reciprocal change of variables is singular at zero. The square of the
subtraction factor compensates this singularity on the closed banks.
-/

open scoped ComplexConjugate

variable {R : ℝ} {g : ℝ → ℂ}

theorem weighted_power_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hμ : 0 ≤ μ)
    (hμ' : μ ≤ 1) (hxR : x ≤ R) (hxy : x * y ≤ z) :
    x * y ^ μ ≤ R ^ (1 - μ) * z ^ μ := by
  have hδ := sub_nonneg.mpr hμ'
  calc
    _ = x ^ (1 - μ) * (x * y) ^ μ := by
      rw [Real.mul_rpow hx hy, ← mul_assoc, ← Real.rpow_add_of_nonneg hx hδ hμ,
        sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx hxR hδ)
      (Real.rpow_le_rpow (mul_nonneg hx hy) hxy hμ)
      (Real.rpow_nonneg (mul_nonneg hx hy) _) (Real.rpow_nonneg (hx.trans hxR) _)

private theorem inv_dist_cancel {z w : ℂ} (hle : ‖z‖ ≤ ‖w‖) :
    ‖z‖ ^ 2 * dist z⁻¹ w⁻¹ ≤ dist z w := by
  by_cases hz : z = 0
  · simp [hz]
  have hw := (norm_pos_iff.mp ((norm_pos_iff.mpr hz).trans_le hle))
  rw [dist_inv_inv₀ hz hw]
  have hprod : 0 < ‖z‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
  refine (mul_le_mul_of_nonneg_right (show ‖z‖ ^ 2 ≤ ‖z‖ * ‖w‖ by
    rw [sq]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _))
    (div_nonneg dist_nonneg hprod.le)).trans_eq ?_
  exact mul_div_cancel₀ _ hprod.ne'

private theorem square_dist_le {z w : ℂ} (hle : ‖z‖ ≤ ‖w‖) :
    ‖z ^ 2 - w ^ 2‖ ≤ 2 * (dist z w * ‖w‖) := by
  rw [sq_sub_sq, norm_mul, ← dist_eq_norm]
  calc
    _ ≤ (2 * ‖w‖) * dist z w :=
      mul_le_mul_of_nonneg_right ((norm_add_le z w).trans (by linarith)) dist_nonneg
    _ = _ := by ring

private theorem twiceBank_dist_ordered (h : Density f μ C) {b : Bool} {z w : ℂ}
    (hz : OnSide b z) (hw : OnSide b w) (hle : ‖z‖ ≤ ‖w‖) (hR : ‖w‖ ≤ R) :
    dist (twiceBank f b z) (twiceBank f b w) ≤
      3 * (factor μ * C) * (2 * R ^ 2) ^ (1 - μ) * dist z w ^ μ := by
  let H := bank f (!b)
  have hC := mul_nonneg (factor_nonneg μ) h.nonneg
  have hdiff : ‖H w⁻¹ - H z⁻¹‖ ≤ factor μ * C * dist z⁻¹ w⁻¹ ^ μ := by
    rw [← dist_eq_norm, dist_comm]
    exact h.toRegular.bank_holder (!b) _ (side_inv hz) _ (side_inv hw)
  have hzero : ‖H 0 - H w⁻¹‖ ≤ factor μ * C * ‖w‖⁻¹ ^ μ := by
    rw [← dist_eq_norm, ← norm_inv, ← dist_zero_left]
    exact h.toRegular.bank_holder (!b) _ (side_of_real _ rfl) _ (side_inv hw)
  have h₁ : ‖z‖ ^ 2 * dist z⁻¹ w⁻¹ ^ μ ≤ (2 * R ^ 2) ^ (1 - μ) * dist z w ^ μ :=
    weighted_power_le (sq_nonneg _) dist_nonneg h.pos.le h.lt_one.le
      (le_trans (pow_le_pow_left₀ (norm_nonneg _) (hle.trans hR) 2)
        (by linarith [sq_nonneg R])) (inv_dist_cancel hle)
  have h₂ : dist z w * ‖w‖ * ‖w‖⁻¹ ^ μ ≤ (2 * R ^ 2) ^ (1 - μ) * dist z w ^ μ := by
    apply weighted_power_le (mul_nonneg dist_nonneg (norm_nonneg _))
      (inv_nonneg.mpr (norm_nonneg _)) h.pos.le h.lt_one.le
    · have hd := (dist_le_norm_add_norm z w).trans (by linarith : ‖z‖ + ‖w‖ ≤ 2 * R)
      rw [sq, ← mul_assoc]
      exact mul_le_mul hd hR (norm_nonneg _) (by linarith [norm_nonneg w])
    · by_cases hw₀ : w = 0
      · simp [hw₀]
      rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₀), mul_one]
  have heq : twiceBank f b z - twiceBank f b w =
      z ^ 2 * (H w⁻¹ - H z⁻¹) + (z ^ 2 - w ^ 2) * (H 0 - H w⁻¹) := by
    unfold twiceBank H
    ring
  rw [dist_eq_norm, heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_left hdiff (sq_nonneg _))
    (mul_le_mul (square_dist_le hle) hzero (norm_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₁ hC, mul_le_mul_of_nonneg_left h₂ hC]

/-- Uniform Hölder control in the first variable on a closed half-disc.
The argument also covers z = 0 and w = 0. -/
theorem Density.twiceBank_dist (h : Density f μ C) {b : Bool} {z w : ℂ}
    (hz : OnSide b z) (hw : OnSide b w) (hzR : ‖z‖ ≤ R) (hwR : ‖w‖ ≤ R) :
    dist (twiceBank f b z) (twiceBank f b w) ≤
      3 * (factor μ * C) * (2 * R ^ 2) ^ (1 - μ) * dist z w ^ μ := by
  rcases le_total ‖z‖ ‖w‖ with hle | hle
  · exact twiceBank_dist_ordered h hz hw hle hwR
  · rw [dist_comm, dist_comm z w]
    exact twiceBank_dist_ordered h hw hz hle hzR

theorem twiceBank_sub {D : ℝ} (hf : Density f μ C) (hg : Density g μ D)
    (b : Bool) (s : ℂ) :
    twiceBank (f - g) b s = twiceBank f b s - twiceBank g b s := by
  have he (z : ℂ) : bank (f - g) (!b) z = bank f (!b) z - bank g (!b) z := by
    have hab := hf.toRegular.bank_add (hg.toRegular.smul (-1)) (!b) z
    rw [hg.toRegular.bank_smul] at hab
    simpa [sub_eq_add_neg] using hab
  simp only [twiceBank, he]
  ring

theorem density_sub {D L : ℝ} (hf : Density f μ C) (hg : Density g μ D)
    (hL : 0 ≤ L) (hm : ∀ x y, dist ((f - g) x) ((f - g) y) ≤ L * dist x y ^ μ) :
    Density (f - g) μ L := by
  refine ⟨⟨hf.pos, hf.lt_one, hL, hf.integral.sub hg.integral, hm⟩, ?_⟩
  intro x hx
  by_contra hx'
  exact hx (by simp only [Pi.sub_apply, hf.vanish hx', hg.vanish hx', sub_self])

/-- A family of compact spectral profiles.
The same Hölder constant C is used at arbitrary transfer. Only the bound
on rectangular increments may depend on a compact transfer set. -/
structure Rows (D : ℂ → ℝ → ℂ) (E : Bool → ℂ → ℝ → ℂ) (μ C : ℝ) : Prop where
  holomorphic : ∀ x, DifferentiableOn ℂ (fun z ↦ D z x) {z | ¬ OnCut z}
  hermitian : ∀ z, ¬ OnCut z → ∀ x, D (star z) x = star (D z x)
  agree : ∀ b z, OnSide b z → ¬ OnCut z → E b z = D z
  chart : ∀ b z, OnSide b z → Density (E b z) μ C
  mixed : ∀ b (K : Set ℂ), K ⊆ {z | OnSide b z} → IsCompact K →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ K, ∀ t' ∈ K, ∀ x y,
      dist ((E b t - E b t') x) ((E b t - E b t') y) ≤ L * dist t t' ^ μ * dist x y ^ μ

/-- The factor 1/π is applied after summing over ordered pairs. -/
def oriented (D : ℂ → ℝ → ℂ) (p : Point) : ℂ := twice (D p.2) p.1

def orientedChart (E : Bool → ℂ → ℝ → ℂ) (a b : Bool) (p : Point) : ℂ :=
  twiceBank (E b p.2) a p.1

variable {D : ℂ → ℝ → ℂ} {E : Bool → ℂ → ℝ → ℂ}

namespace Rows

theorem pos (h : Rows D E μ C) : 0 < μ := (h.chart true 0 (side_of_real _ rfl)).pos

theorem lt_one (h : Rows D E μ C) : μ < 1 := (h.chart true 0 (side_of_real _ rfl)).lt_one

theorem nonneg (h : Rows D E μ C) : 0 ≤ C := (h.chart true 0 (side_of_real _ rfl)).nonneg

theorem row (h : Rows D E μ C) {z : ℂ} (hz : ¬ OnCut z) : Density (D z) μ C := by
  have hs := onSide_chartSign true z
  rw [← h.agree _ _ hs hz]
  exact h.chart _ _ hs

/-- Both variables may move simultaneously in the closed chart. -/
theorem holder (h : Rows D E μ C) (a b : Bool) :
    CompactHolder μ (pairSide a b) (orientedChart E a b) := by
  intro K hs hK
  obtain ⟨R, hR, hr⟩ := hK.isBounded.exists_pos_norm_le
  have hS : Prod.snd '' K ⊆ {z | OnSide b z} := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hs hp).2
  obtain ⟨L, hL, hΔ⟩ := h.mixed b _ hS (hK.image continuous_snd)
  let C₁ := 3 * (factor μ * C) * (2 * R ^ 2) ^ (1 - μ)
  let C₂ := factor μ * L * R ^ (2 - μ)
  have hC := h.nonneg
  have hF := factor_nonneg μ
  have h₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have h₂ : 0 ≤ C₂ := by unfold C₂; positivity
  refine ⟨C₁ + C₂, add_nonneg h₁ h₂, ?_⟩
  intro p hp q hq
  have hpR := (norm_fst_le p).trans (hr p hp)
  have hqR := (norm_fst_le q).trans (hr q hq)
  have hf := h.chart b p.2 (hs hp).2
  have hg := h.chart b q.2 (hs hq).2
  have hdp : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hdt : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  have hsub := density_sub hf hg (mul_nonneg hL (Real.rpow_nonneg dist_nonneg μ))
    (hΔ p.2 (mem_image_of_mem Prod.snd hp) q.2 (mem_image_of_mem Prod.snd hq))
  rw [add_mul]
  refine (dist_triangle _ (twiceBank (E b p.2) a q.1) _).trans (add_le_add ?_ ?_)
  · exact (hf.twiceBank_dist (hs hp).1 (hs hq).1 hpR hqR).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdp h.pos.le) h₁)
  · change dist (twiceBank (E b p.2) a q.1) (twiceBank (E b q.2) a q.1) ≤ _
    rw [dist_eq_norm, ← twiceBank_sub hf hg]
    refine (hsub.norm_twiceBank_le (hs hq).1).trans ?_
    have hm : 0 ≤ 2 - μ := by linarith [h.lt_one]
    calc
      _ ≤ factor μ * (L * dist p q ^ μ) * R ^ (2 - μ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdt h.pos.le) hL) hF)
          (Real.rpow_le_rpow (norm_nonneg _) hqR hm) (by positivity) (by positivity)
      _ = C₂ * dist p q ^ μ := by unfold C₂; ring

private def integrand (D : ℂ → ℝ → ℂ) (p : Point) (x : ℝ) : ℂ :=
  p.1 ^ 2 * (1 - x * p.1)⁻¹ * (kernel 0 x * D p.2 x)

private theorem measurable (h : Rows D E μ C) {p : Point} (hp : p ∈ pairDomain) :
    AEStronglyMeasurable (integrand D p) := by
  have hk : Measurable (fun x : ℝ ↦ p.1 ^ 2 * (1 - x * p.1)⁻¹) := by fun_prop
  exact hk.aestronglyMeasurable.mul
    ((kernel_measurable _).aestronglyMeasurable.mul (h.row hp.2).integral.aestronglyMeasurable)

private theorem differentiable (h : Rows D E μ C) (x : ℝ) :
    DifferentiableOn ℂ (fun p ↦ integrand D p x) pairDomain := by
  by_cases hx : x ∈ Ioc (0 : ℝ) (1 / 4)
  · have hd := (h.holomorphic x).comp (s := pairDomain) differentiableOn_snd (fun _ hp ↦ hp.2)
    have hs : DifferentiableOn ℂ (fun p : Point ↦ (1 - (x : ℂ) * p.1)⁻¹) pairDomain :=
      (differentiableOn_const _ |>.sub (differentiableOn_fst.const_mul (x : ℂ))).inv
        (fun _ hp ↦ sub_ne_zero_of_support (Ioc_subset_Icc_self hx) hp.1)
    exact ((differentiableOn_fst.pow 2).mul hs).mul (hd.const_mul _)
  · refine (differentiableOn_const (0 : ℂ)).congr ?_
    intro p hp
    simp [integrand, (h.row hp.2).vanish hx]

private theorem dominated (h : Rows D E μ C) (p : Point) (hp : p ∈ pairDomain) :
    ∃ V ∈ 𝓝 p, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ x : ℝ, ∀ q ∈ V, ‖integrand D q x‖ ≤ g x := by
  have ho : IsOpen pairDomain :=
    (isClosed_onCut.isOpen_compl.preimage continuous_fst).inter
      (isClosed_onCut.isOpen_compl.preimage continuous_snd)
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  let H : Point × ℝ → ℂ := fun a ↦ a.1.1 ^ 2 * (1 - a.2 * a.1.1)⁻¹
  have hc : ContinuousOn H (closedBall p r ×ˢ Icc (0 : ℝ) (1 / 4)) := by
    unfold H
    exact (by fun_prop : Continuous (fun a : Point × ℝ ↦ a.1.1 ^ 2)).continuousOn.mul
      ((by fun_prop : Continuous (fun a : Point × ℝ ↦ (1 : ℂ) - a.2 * a.1.1)).continuousOn.inv₀
        (fun _ ha ↦ sub_ne_zero_of_support ha.2 (hs ha.1).1))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p r).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hm : 0 ≤ M := (norm_nonneg _).trans
    (hM (p, 0) ⟨mem_closedBall_self hr.le, le_rfl, by norm_num⟩)
  refine ⟨closedBall p r, closedBall_mem_nhds _ hr, fun x ↦ M * majorant μ C x,
    (majorant_integrable h.pos h.lt_one _).const_mul _, ae_of_all _ ?_⟩
  intro x q hq
  have hf := h.row (hs hq).2
  by_cases hx : x ∈ Ioc (0 : ℝ) (1 / 4)
  · rw [integrand, norm_mul]
    exact mul_le_mul (hM (q, x) ⟨hq, Ioc_subset_Icc_self hx⟩)
      (hf.norm_kernel_mul_le le_rfl x) (norm_nonneg _) hm
  · rw [integrand, hf.vanish hx, mul_zero, mul_zero, norm_zero]
    exact mul_nonneg hm (majorant_nonneg _ h.nonneg _)

/-- Joint holomorphy, including at s = 0. The controlling weight at x = 0
is the integrable power x^(μ−1). -/
theorem differentiableOn_oriented (h : Rows D E μ C) : DifferentiableOn ℂ (oriented D) pairDomain := by
  have ho : IsOpen pairDomain :=
    (isClosed_onCut.isOpen_compl.preimage continuous_fst).inter
      (isClosed_onCut.isOpen_compl.preimage continuous_snd)
  refine (Complex.differentiableOn_integral_of_locally_dominated (μ := volume)
    (Φ := integrand D) ho (fun _ hp ↦ h.measurable hp) (ae_of_all _ h.differentiable)
    h.dominated).congr ?_
  exact fun _ hp ↦ (h.row hp.2).twice_eq_integral hp.1

theorem star_oriented (h : Rows D E μ C) (p : Point) (hp : p ∈ pairDomain) :
    oriented D (star p.1, star p.2) = star (oriented D p) := by
  have ht (s : ℂ) : transform (D (star p.2)) (star s) = star (transform (D p.2) s) := by
    change (∫ x, kernel (conj s) x * D (star p.2) x) = conj (∫ x, kernel s x * D p.2 x)
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have he : D (star p.2) x = conj (D p.2 x) := h.hermitian _ hp.2 x
    simp only [kernel, map_mul, map_inv₀, map_sub, Complex.conj_ofReal, he]
  have hz := ht 0
  rw [star_zero] at hz
  simp only [oriented, twice, hz, ← star_inv₀, ht, star_mul, star_pow, star_sub, mul_comm]

/-- The oriented kernel realizes all four raw quadrant charts. -/
theorem pair (h : Rows D E μ C) :
    PairBlock (2 - μ) (oriented D) (orientedChart E) := by
  refine ⟨h.differentiableOn_oriented, h.star_oriented, ?_, ?_, μ, h.pos, h.holder⟩
  · have hC := mul_nonneg (factor_nonneg μ) h.nonneg
    refine ⟨factor μ * C, hC, fun p hp ↦ ?_⟩
    refine ((h.row hp.2).norm_twice_le hp.1).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (by linarith [norm_nonneg p.2]) (by linarith [h.lt_one])) hC
  · intro a b p hs hp
    rw [orientedChart, h.agree _ _ hs.2 hp.2]
    exact (h.row hp.2).agree a hp.1

end Rows

/-- The complete twice-subtracted term, including all six orientations and 1/π. -/
def reconstructed (D : ℂ → ℝ → ℂ) : Point → ℂ :=
  Real.pi⁻¹ • sixSum (oriented D)

def reconstructedBanks (E : Bool → ℂ → ℝ → ℂ) : Bank → Point → ℂ :=
  Real.pi⁻¹ • sixBanks (orientedChart E)

theorem Rows.reconstruct (h : Rows D E μ C) :
    AnalyticBlock (2 - μ) (reconstructed D) (reconstructedBanks E) :=
  (h.pair.sixSumBlock (by linarith [h.lt_one])).smul _

theorem reconstructed_crossing (D : ℂ → ℝ → ℂ) (p : Point) :
    reconstructed D p = reconstructed D (p.2, p.1) ∧
    reconstructed D p = reconstructed D (p.1, coordinate .u p) := by
  obtain ⟨h₁, h₂⟩ := sixSum_crossing (oriented D) p
  exact ⟨congrArg (fun z : ℂ ↦ Real.pi⁻¹ • z) h₁, congrArg (fun z : ℂ ↦ Real.pi⁻¹ • z) h₂⟩

/-! ## Compression of logarithmically Hölder energy rows -/

/-- A profile at fixed transfer in the original energy variable. -/
structure TailEstimate (f : ℝ → ℂ) (μ C : ℝ) : Prop where
  pos : 0 < μ
  lt_one : μ < 1
  nonneg : 0 ≤ C
  low : ∀ y : ℝ, 0 < y → y < 4 → f y = 0
  size : ∀ y : ℝ, 0 < y → ‖f y‖ ≤ C * y ^ (2 - μ)
  relative : ∀ y : ℝ, 0 < y → ∀ w : ℝ, y ≤ w → w ≤ 2 * y →
    dist (f w) (f y) ≤ C * y ^ (2 - μ) * (Real.log (w / y)) ^ μ

/-- Inverse-energy chart with the two subtraction factors absorbed. -/
def compress (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then (x : ℂ) ^ 2 * f x⁻¹ else 0

theorem compress_sub (f g : ℝ → ℂ) : compress (f - g) = compress f - compress g := by
  funext x
  by_cases hx : 0 < x <;> simp [compress, hx, mul_sub]

/-- The once-subtracted comparison for the paired high-energy estimate. -/
theorem mul_compress_raised (f : ℝ → ℂ) (x : ℝ) :
    compress f x = (x : ℂ) * compress (fun y ↦ (y : ℂ) * f y) x := by
  by_cases hx : 0 < x
  · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [compress, compress, ite_eq_left hx, ite_eq_left hx, Complex.ofReal_inv]
    field_simp
  · simp [compress, hx]

theorem compress_inv (f : ℝ → ℂ) {s : ℝ} (hs : 0 < s) :
    (s : ℂ) ^ 2 * compress f s⁻¹ = f s := by
  rw [compress, ite_eq_left (inv_pos.mpr hs), inv_inv, Complex.ofReal_inv, ← mul_assoc,
    ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_pow, one_mul]

private theorem scaled_rpow {x : ℝ} (hx : 0 < x) (μ : ℝ) :
    x ^ 2 * (x⁻¹) ^ (2 - μ) = x ^ μ := by
  rw [Real.inv_rpow hx.le, Real.rpow_sub hx, Real.rpow_two, inv_div]
  exact mul_div_cancel₀ _ (by positivity)

private theorem double_rpow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 2 * y) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) : x ^ μ ≤ 2 * y ^ μ :=
  calc
    _ ≤ (2 * y) ^ μ := Real.rpow_le_rpow hx hxy hμ
    _ = (2 : ℝ) ^ μ * y ^ μ := Real.mul_rpow (by norm_num) hy
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hμ')
      (Real.rpow_nonneg hy _)

namespace TailEstimate

/-- Multiplying a row of order 1−μ by y gives a row of order 2−μ.
The Hölder exponent is unchanged on every pair of adjacent scales. -/
theorem raised (hp : 0 < μ) (hu : μ < 1) (hn : 0 ≤ C)
    (hlow : ∀ y : ℝ, 0 < y → y < 4 → f y = 0)
    (hsz : ∀ y : ℝ, 0 < y → ‖f y‖ ≤ C * y ^ (1 - μ))
    (hrel : ∀ y : ℝ, 0 < y → ∀ w : ℝ, y ≤ w → w ≤ 2 * y →
      dist (f w) (f y) ≤ C * y ^ (1 - μ) * (Real.log (w / y)) ^ μ) :
    TailEstimate (fun y ↦ (y : ℂ) * f y) μ (4 * C) := by
  have he (y : ℝ) (hy : 0 < y) : y ^ (2 - μ) = y * y ^ (1 - μ) := by
    rw [show 2 - μ = 1 + (1 - μ) by ring, Real.rpow_add hy, Real.rpow_one]
  refine ⟨hp, hu, by positivity, fun y hy hlt ↦ by rw [hlow y hy hlt, mul_zero], ?_, ?_⟩
  · intro y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, he y hy]
    refine (mul_le_mul_of_nonneg_left (hsz y hy) hy.le).trans ?_
    have : 0 ≤ C * y * y ^ (1 - μ) := by positivity
    linarith only [this]
  intro y hy w hyw hw₂
  have hw := hy.trans_le hyw
  have hlo := Real.log_nonneg ((one_le_div hy).mpr hyw)
  have hup : Real.log (w / y) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (div_pos hw hy)).trans
      (by linarith [(div_le_iff₀ hy).mpr hw₂])
  have hdiff : w - y ≤ 2 * y * Real.log (w / y) ^ μ := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hy hw)
    rw [show y / w = (w / y)⁻¹ by rw [inv_div], Real.log_inv] at hl
    have hh : w - y ≤ w * Real.log (w / y) := by
      have hh := mul_le_mul_of_nonneg_left hl hw.le
      rw [mul_sub, inv_div, mul_div_cancel₀ y hw.ne', mul_one] at hh
      linarith only [hh]
    exact hh.trans
      (mul_le_mul hw₂ (Real.self_le_rpow_of_le_one hlo hup hu.le) hlo (by positivity))
  rw [dist_eq_norm, show (w : ℂ) * f w - y * f y =
    (w : ℂ) * (f w - f y) + ((w - y : ℝ) : ℂ) * f y by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hyw), ← dist_eq_norm, he y hy]
  refine (add_le_add (mul_le_mul hw₂ (hrel y hy w hyw hw₂) dist_nonneg (by positivity))
    (mul_le_mul hdiff (hsz y hy) (norm_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem supported (h : TailEstimate f μ C) :
    Function.support (compress f) ⊆ Ioc 0 (1 / 4) := by
  intro x hx
  have hx₀ : 0 < x := by
    by_contra hn
    exact hx (by simp [compress, hn])
  refine ⟨hx₀, le_of_not_gt fun hn ↦ hx ?_⟩
  have hsmall : x⁻¹ < 4 := (inv_lt_iff_one_lt_mul₀ hx₀).mpr (by linarith)
  simp [compress, hx₀, h.low x⁻¹ (inv_pos.mpr hx₀) hsmall]

theorem norm_compress (h : TailEstimate f μ C) {x : ℝ} (hx : 0 < x) :
    ‖compress f x‖ ≤ C * x ^ μ := by
  rw [compress, ite_eq_left hx, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx.le]
  refine (mul_le_mul_of_nonneg_left (h.size x⁻¹ (inv_pos.mpr hx)) (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm, scaled_rpow hx]

private theorem far (h : TailEstimate f μ C) {x y : ℝ} (hx : 0 < x) (hxy : 2 * x ≤ y) :
    dist (compress f x) (compress f y) ≤ 4 * C * (y - x) ^ μ := by
  have hC := h.nonneg
  have hd : 0 ≤ y - x := by linarith
  have h1 := double_rpow_le hx.le hd (by linarith) h.pos.le h.lt_one.le
  have hy : 0 < y := by linarith
  have h2 := double_rpow_le hy.le hd (by linarith) h.pos.le h.lt_one.le
  exact (dist_le_norm_add_norm _ _).trans
    ((add_le_add (h.norm_compress hx) (h.norm_compress hy)).trans
      (by linarith only [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 hC]))

private theorem log_factor {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (h₂ : y ≤ 2 * x) :
    0 ≤ Real.log (x⁻¹ / y⁻¹) ∧ y * Real.log (x⁻¹ / y⁻¹) ≤ 2 * (y - x) := by
  have hy := hx.trans_le hxy
  rw [show x⁻¹ / y⁻¹ = y / x by rw [div_inv_eq_mul, div_eq_mul_inv, mul_comm]]
  refine ⟨Real.log_nonneg ((one_le_div hx).mpr hxy), ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hy.le).trans ?_
  rw [div_sub_one hx.ne', ← mul_div_assoc, div_le_iff₀ hx]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hxy)]

private theorem near (h : TailEstimate f μ C) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (h₂ : y ≤ 2 * x) :
    dist (compress f x) (compress f y) ≤ 4 * C * (y - x) ^ μ := by
  have hC := h.nonneg
  have hy := hx.trans_le hxy
  have hd : 0 ≤ y - x := by linarith
  obtain ⟨hl, hlog⟩ := log_factor hx hxy h₂
  have ha : x ^ 2 * dist (f x⁻¹) (f y⁻¹) ≤ 2 * C * (y - x) ^ μ := by
    have hs := h.relative y⁻¹ (inv_pos.mpr hy) x⁻¹ (inv_anti₀ hx hxy)
      (by rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hx, ← mul_div_right_comm,
             one_le_div hy]; linarith)
    calc
      _ ≤ y ^ 2 * (C * y⁻¹ ^ (2 - μ) * Real.log (x⁻¹ / y⁻¹) ^ μ) :=
        mul_le_mul (pow_le_pow_left₀ hx.le hxy _) hs dist_nonneg (sq_nonneg _)
      _ = C * (y * Real.log (x⁻¹ / y⁻¹)) ^ μ := by
        rw [Real.mul_rpow hy.le hl, ← scaled_rpow hy μ]
        ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (double_rpow_le
          (mul_nonneg hy.le hl) hd hlog h.pos.le h.lt_one.le) hC]
  have hb : (y ^ 2 - x ^ 2) * ‖f y⁻¹‖ ≤ 2 * C * (y - x) ^ μ := by
    have ht : (y - x) / y * y ^ μ ≤ (y - x) ^ μ := by
      have hw := weighted_power_le (div_nonneg hd hy.le) hy.le h.pos.le h.lt_one.le
        ((div_le_one hy).mpr (by linarith : y - x ≤ y))
        (le_of_eq (div_mul_cancel₀ (y - x) hy.ne'))
      simpa using hw
    calc
      _ ≤ (2 * (y - x) * y) * (C * y⁻¹ ^ (2 - μ)) :=
        mul_le_mul (by nlinarith [sq_nonneg (y - x)]) (h.size y⁻¹ (inv_pos.mpr hy))
          (norm_nonneg _) (by positivity)
      _ = 2 * C * ((y - x) / y * y ^ μ) := by
        rw [← scaled_rpow hy μ]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  have he : compress f x - compress f y =
      (x : ℂ) ^ 2 * (f x⁻¹ - f y⁻¹) - ((y ^ 2 - x ^ 2 : ℝ) : ℂ) * f y⁻¹ := by
    simp only [compress, ite_eq_left hx, ite_eq_left hy]
    push_cast
    ring
  rw [dist_eq_norm, he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (sub_nonneg.mpr
      (pow_le_pow_left₀ hx.le hxy 2)), ← dist_eq_norm]
  linarith only [ha, hb]

private theorem ordered (h : TailEstimate f μ C) {x y : ℝ} (hxy : x ≤ y) :
    dist (compress f x) (compress f y) ≤ 4 * C * dist x y ^ μ := by
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hc := h.nonneg
  have hd := sub_nonneg.mpr hxy
  by_cases hx : 0 < x
  · rcases le_total (2 * x) y with h₂ | h₂
    · exact h.far hx h₂
    · exact h.near hx hxy h₂
  rw [compress, ite_eq_right hx, dist_zero_left]
  by_cases hy : 0 < y
  · exact (h.norm_compress hy).trans
      (mul_le_mul (by linarith) (Real.rpow_le_rpow hy.le (by linarith) h.pos.le)
        (by positivity) (by positivity))
  rw [compress, ite_eq_right hy, norm_zero]
  positivity

theorem holder (h : TailEstimate f μ C) (x y : ℝ) :
    dist (compress f x) (compress f y) ≤ 4 * C * dist x y ^ μ := by
  rcases le_total x y with hxy | hxy
  · exact h.ordered hxy
  rw [dist_comm, dist_comm x y]
  exact h.ordered hxy

/-- Compression turns local logarithmic estimates into precisely the global
Hölder hypothesis needed at both ends of the compact interval. -/
theorem density (h : TailEstimate f μ C) : Density (compress f) μ (4 * C) := by
  have hc := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h.nonneg
  have hcont : Continuous (compress f) := continuousOn_univ.mp
    ((CompactHolder.of_bound hc (s := univ) (fun x _ y _ ↦ h.holder x y)).continuousOn h.pos)
  have hk : HasCompactSupport (compress f) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (h.supported.trans Ioc_subset_Icc_self)
  exact ⟨⟨h.pos, h.lt_one, hc, hcont.integrable_of_hasCompactSupport hk, h.holder⟩, h.supported⟩

end TailEstimate

end Froissart.Reconstruction
