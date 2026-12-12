module

public import Froissart.BoundaryDensity
public import Froissart.CauchyJump
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unbounded energy integral and its discontinuities

The inverse-energy Cauchy transform from BoundaryDensity equals the original
twice-subtracted integral. For a family of transfer charts the six-term sum
has two distinct types of jumps. Delayed energy support separates the compact
feedback from the high-energy absorption. The last section gives a one-time
interpolation for fixed data, independent of an iterative norm estimate.
-/

@[expose] public section

noncomputable section

namespace Froissart.Reconstruction

open Set Filter Metric MeasureTheory Froissart.Cauchy
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {f : ℝ → ℂ} {μ C : ℝ}

/-- Original K₂(y;s) E(y), before the external normalization 1/π. -/
def energyIntegrand (f : ℝ → ℂ) (s : ℂ) (y : ℝ) : ℂ :=
  s ^ 2 / ((y : ℂ) ^ 2 * (y - s)) * f y

private theorem image_inv_positive :
    (fun x : ℝ ↦ x⁻¹) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact inv_pos.mpr hy
  · exact fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩

private theorem energy_change {s : ℂ} {x : ℝ} (hx : 0 < x) (f : ℝ → ℂ) :
    |-(x ^ 2)⁻¹| • energyIntegrand f s x⁻¹ =
      s ^ 2 * (1 - x * s)⁻¹ * (kernel 0 x * compress f x) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hden : (x : ℂ)⁻¹ - s = (x : ℂ)⁻¹ * (1 - x * s) := by
    rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hx', one_mul]
  rw [energyIntegrand, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_inv, Complex.ofReal_pow,
    hden, compress, ite_eq_left hx, kernel, sub_zero, div_eq_mul_inv]
  simp only [mul_inv, inv_pow, inv_inv]
  field_simp

theorem Density.energy_of_offSpectrum (h : Density (compress f) μ C) {s : ℂ}
    (hs : OffSpectrum (compress f) s) :
    twice (compress f) s = ∫ y in Ioi 0, energyIntegrand f s y := by
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) (Ioi 0) x :=
    fun _ hx ↦ (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt
  have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn (energyIntegrand f s)
  rw [image_inv_positive] at hi
  rw [hi, h.integral_of_offSpectrum hs]
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) ?_).symm ?_
  · exact fun x hx ↦ by simp [compress, show ¬ 0 < x from hx]
  · exact setIntegral_congr_fun measurableSet_Ioi (fun _ hx ↦ (energy_change hx f).symm)

/-- Absolute integrability on the original, unbounded energy range. -/
theorem Density.integrable_of_offSpectrum (h : Density (compress f) μ C) {s : ℂ}
    (hs : OffSpectrum (compress f) s) :
    IntegrableOn (energyIntegrand f s) (Ioi 0) := by
  let H := fun x : ℝ ↦ s ^ 2 * (1 - x * s)⁻¹
  have hc : ContinuousOn H (tsupport (compress f)) :=
    continuousOn_const.mul ((show Continuous (fun x : ℝ ↦ 1 - x * s) by fun_prop).continuousOn.inv₀
      hs)
  obtain ⟨M, hM⟩ := h.compact.isCompact.exists_bound_of_continuousOn hc
  have hf : Integrable (fun x ↦ H x * (kernel 0 x * compress f x)) := by
    have hm : Measurable H := by unfold H; fun_prop
    refine (h.integrable_zero.norm.const_mul M).mono'
      (hm.aestronglyMeasurable.mul h.integrable_zero.aestronglyMeasurable) (ae_of_all _ ?_)
    intro x
    by_cases hx : x ∈ tsupport (compress f)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) (Ioi 0) x :=
    fun _ hx ↦ (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn (energyIntegrand f s)
  rw [image_inv_positive] at hi
  exact hi.mpr ((integrableOn_congr_fun (fun _ hx ↦ energy_change hx f) measurableSet_Ioi).mpr
    hf.integrableOn)

theorem Density.eq_energy_integral (h : Density (compress f) μ C) {s : ℂ} (hs : ¬ OnCut s) :
    twice (compress f) s = ∫ y in Ioi 0, energyIntegrand f s y :=
  h.energy_of_offSpectrum (h.offSpectrum hs)

theorem Density.integrable_energy (h : Density (compress f) μ C) {s : ℂ} (hs : ¬ OnCut s) :
    IntegrableOn (energyIntegrand f s) (Ioi 0) :=
  h.integrable_of_offSpectrum (h.offSpectrum hs)

/-- Unbounded energy data. The transfer regularity is local on the closed lips.
For the mixed estimate the function being bounded is an actual row difference. -/
structure Family (F : ℝ → ℂ → ℂ) (G : ℝ → Bool → ℂ → ℂ) (μ C : ℝ) : Prop where
  holomorphic : ∀ y : ℝ, 0 < y → DifferentiableOn ℂ (F y) {z | ¬ OnCut z}
  hermitian : ∀ y : ℝ, 0 < y → ∀ z, ¬ OnCut z → F y (star z) = star (F y z)
  agree : ∀ y : ℝ, 0 < y → ∀ b z, OnSide b z → ¬ OnCut z → G y b z = F y z
  chart : ∀ b z, OnSide b z → TailEstimate (fun y ↦ G y b z) μ C
  mixed : ∀ b (K : Set ℂ), K ⊆ {z | OnSide b z} → IsCompact K →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ K, ∀ t' ∈ K,
      TailEstimate (fun y ↦ G y b t - G y b t') μ (L * dist t t' ^ μ)

def compressedRows (F : ℝ → ℂ → ℂ) (z : ℂ) : ℝ → ℂ := compress (fun y ↦ F y z)

def compressedCharts (G : ℝ → Bool → ℂ → ℂ) (b : Bool) (z : ℂ) : ℝ → ℂ :=
  compress (fun y ↦ G y b z)

variable {F : ℝ → ℂ → ℂ} {G : ℝ → Bool → ℂ → ℂ}

/-- All four analytic hypotheses and the mixed Hölder estimate are inherited
from the original energy rows. -/
theorem Family.rows (h : Family F G μ C) :
    Rows (compressedRows F) (compressedCharts G) μ (4 * C) := by
  refine ⟨?_, ?_, ?_, fun b z hz ↦ (h.chart b z hz).density, ?_⟩
  · intro x
    by_cases hx : 0 < x
    · simp only [compressedRows, compress, ite_eq_left hx]
      exact (h.holomorphic _ (inv_pos.mpr hx)).const_mul _
    · simp only [compressedRows, compress, ite_eq_right hx]
      exact differentiableOn_const _
  · intro z hz x
    by_cases hx : 0 < x
    · simp only [compressedRows, compress, ite_eq_left hx,
        h.hermitian _ (inv_pos.mpr hx) _ hz, star_mul, star_pow]
      simp [mul_comm]
    · simp [compressedRows, compress, hx]
  · intro b z hs hz
    funext x
    by_cases hx : 0 < x
    · simp [compressedCharts, compressedRows, compress, hx, h.agree _ (inv_pos.mpr hx) b z hs hz]
    · simp [compressedCharts, compressedRows, compress, hx]
  · intro b K hs hK
    obtain ⟨L, hL, hΔ⟩ := h.mixed b K hs hK
    refine ⟨4 * L, by positivity, fun t ht t' ht' x y ↦ ?_⟩
    have hdiff := (hΔ t ht t' ht').holder x y
    have heq : compressedCharts G b t - compressedCharts G b t' =
        compress (fun y ↦ G y b t - G y b t') :=
      (compress_sub (fun y ↦ G y b t) (fun y ↦ G y b t')).symm
    rw [heq, mul_assoc 4 L]
    exact hdiff

/-- Reconstruction at every ordered off-cut pair, in the original y variable. -/
theorem Family.oriented_integral (h : Family F G μ C) {p : Point} (hp : p ∈ pairDomain) :
    IntegrableOn (energyIntegrand (fun y ↦ F y p.2) p.1) (Ioi 0) ∧
    oriented (compressedRows F) p = ∫ y in Ioi 0, energyIntegrand (fun y ↦ F y p.2) p.1 y := by
  have hr : Density (compress (fun y ↦ F y p.2)) μ (4 * C) := h.rows.row hp.2
  exact ⟨hr.integrable_energy hp.1, hr.eq_energy_integral hp.1⟩

/-- All three cuts, one exponent below two, and both transpositions for the
actual six-term reconstruction. -/
theorem Family.reconstruction (h : Family F G μ C) :
    0 < 2 - μ ∧ 2 - μ < 2 ∧
    AnalyticBlock (2 - μ) (reconstructed (compressedRows F))
      (reconstructedBanks (compressedCharts G)) ∧
    ∀ p ∈ domain,
      reconstructed (compressedRows F) p = reconstructed (compressedRows F) (p.2, p.1) ∧
      reconstructed (compressedRows F) p =
        reconstructed (compressedRows F) (p.1, coordinate .u p) :=
  ⟨by linarith [h.rows.lt_one], by linarith [h.rows.pos], h.rows.reconstruct,
    fun p _ ↦ reconstructed_crossing _ p⟩

/-! ## Absorptive parts and double discontinuities -/

/-- Hermitian symmetry transports all incident labels, including simultaneous cuts. -/
theorem conjugate_bank {A : Point → ℂ} {B : Bank → Point → ℂ}
    (hb : HasBankValues A B)
    (hr : ∀ p ∈ domain, A (star p.1, star p.2) = star (A p))
    (b : Bank) {p : Point} (hp : p ∉ domain) :
    star (B b p) = B (fun j ↦ !(b j)) (star p.1, star p.2) := by
  let φ : Point → Point := fun p ↦ (star p.1, star p.2)
  have hcut (j : Channel) (q : Point) :
      OnCut (coordinate j (φ q)) ↔ OnCut (coordinate j q) := by
    unfold φ
    rw [coordinate_star]
    simp [OnCut]
  refine bank_map hb (φ := φ) (g := star) (by unfold φ; fun_prop)
    continuous_star (fun q hq ↦ (hr q hq).symm) hp ?_ ?_
  · exact fun h ↦ hp (fun j hj ↦ h j ((hcut j p).mpr hj))
  · intro q hq
    refine ⟨fun j hj ↦ hq.1 j ((hcut j q).mp hj), ?_⟩
    intro j hj
    have hs := hq.2 j ((hcut j p).mp hj)
    unfold φ
    rw [coordinate_star]
    cases he : b j <;> simp [he, OnSide] at hs ⊢ <;> linarith

/-- Convert the jump of the t variable to the imaginary part of the pinned
physical trace using the s,t crossing and reflection of the same amplitude. -/
theorem physical_tJump {n : ℝ} {A : Point → ℂ} {B : Bank → Point → ℂ}
    (h : AnalyticBlock n A B) (hcross : ∀ p ∈ domain, A p = A (p.2, p.1))
    {s t : ℝ} (hs : 4 ≤ s) (ht : t ∈ Icc (4 - s) 0) (a c : Bool) :
    tJump B a c (t, s) = (2 * Complex.I) * (upperTrace B s t).im := by
  have hp : ((t : ℂ), (s : ℂ)) ∉ domain :=
    fun h' ↦ h' .t (by simpa [OnCut, coordinate] using hs)
  have he (d : Bool) : B (bankSigns a d c) (t, s) = B (fun _ ↦ d) (t, s) := by
    refine bank_eq_of_open_lips h.boundary h.boundary hp ?_
    intro j hj hgt
    cases j
    · simp [coordinate] at hgt
      linarith [ht.2]
    · rfl
    · simp [coordinate] at hgt
      linarith [ht.1]
  let σ : Channel → Channel
    | .s => .t
    | .t => .s
    | .u => .u
  have hσ : Function.Surjective σ := fun j ↦ ⟨σ j, by cases j <;> rfl⟩
  have hcoord (j : Channel) (q : Point) : coordinate j (q.2, q.1) = coordinate (σ j) q := by
    cases j <;> simp [coordinate, σ]; ring
  have hplus : B (fun _ ↦ true) (t, s) = upperTrace B s t :=
    bank_crossing h.boundary (φ := fun q ↦ (q.2, q.1)) (by fun_prop)
      hσ hcoord hcross _ hp
  have hminus : star (B (fun _ ↦ true) (t, s)) = B (fun _ ↦ false) (t, s) := by
    simpa using conjugate_bank h.boundary h.hermitian (fun _ ↦ true) hp
  rw [tJump, he true, he false, ← hminus, hplus]
  apply Complex.ext <;> simp; ring

/-- Inversion reverses the bank, and the subtraction reverses the jump back. -/
theorem Density.jump (h : Density (compress f) μ C) {s : ℝ} (hs : 0 < s) :
    twiceBank (compress f) true s - twiceBank (compress f) false s =
      (2 * Real.pi * Complex.I : ℂ) * f s := by
  simp only [twiceBank, Bool.not_true, Bool.not_false, h.bank_zero, ← Complex.ofReal_inv]
  rw [← mul_sub, sub_sub_sub_cancel_left, h.toRegular.bank_jump, smul_eq_mul,
    mul_left_comm, compress_inv f hs]

theorem Family.jumpFirst_chart (h : Family F G μ C) {v : ℝ} (hv : 0 < v)
    (a : Bool) (x : ℝ) :
    jumpFirst (orientedChart (compressedCharts G)) a (v, x) =
      (2 * Real.pi * Complex.I : ℂ) * G v a x := by
  rw [jumpFirst, pairBank_real, pairBank_real]
  exact (h.chart a x (real_side a x)).density.jump hv

/-- The unnormalized jump of the compact transfer density. -/
def transferJump (G : ℝ → Bool → ℂ → ℂ) (v : ℝ) : ℝ → ℂ :=
  fun y ↦ G y true v - G y false v

theorem Family.jumpSecond_chart (h : Family F G μ C) (a : Bool) (x v : ℝ) :
    jumpSecond (orientedChart (compressedCharts G)) a (x, v) =
      twiceBank (compress (transferJump G v)) a x := by
  rw [jumpSecond, pairBank_real, pairBank_real]
  have he : compress (transferJump G v) =
      compressedCharts G true v - compressedCharts G false v :=
    compress_sub (fun y ↦ G y true v) (fun y ↦ G y false v)
  rw [he]
  exact (twiceBank_sub (h.chart true v (real_side _ _)).density
    (h.chart false v (real_side _ _)).density a x).symm

/-- Both terms of the feedback formula before either spectral support restriction.
Here u = 4−x−v is written out to keep every bank label visible. -/
theorem Family.feedback (h : Family F G μ C) {v : ℝ} (hv : 0 < v) (x : ℝ) (a c : Bool) :
    tJump (reconstructedBanks (compressedCharts G)) a c (x, v) =
      (2 * Complex.I) * (G v a x + G v c ((4 - x - v : ℝ) : ℂ)) +
      (Real.pi : ℂ)⁻¹ * (twiceBank (compress (transferJump G v)) a x +
        twiceBank (compress (transferJump G v)) c ((4 - x - v : ℝ) : ℂ)) := by
  have hsmul (B : Bank → Point → ℂ) (r : ℝ) (p : Point) :
      tJump (r • B) a c p = (r : ℂ) * tJump B a c p := by
    simp only [tJump, Pi.smul_apply, Complex.real_smul, mul_sub]
  rw [reconstructedBanks, hsmul, Complex.ofReal_inv, tJump_sixBanks]
  simp only [pairCoordinates, coordinate,
    show (4 : ℂ) - x - v = ((4 - x - v : ℝ) : ℂ) by push_cast; rfl,
    h.jumpFirst_chart hv, h.jumpSecond_chart]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Above the compact transfer support only the two energy discontinuities remain. -/
theorem Family.high_feedback (h : Family F G μ C) {v : ℝ} (hv : 0 < v)
    (hgap : ∀ y : ℝ, 0 < y → G y true v = G y false v) (x : ℝ) (a c : Bool) :
    tJump (reconstructedBanks (compressedCharts G)) a c (x, v) =
      (2 * Complex.I) * (G v a x + G v c ((4 - x - v : ℝ) : ℂ)) := by
  have he : compressedCharts G true v = compressedCharts G false v := by
    funext z
    by_cases hz : 0 < z
    · simp [compressedCharts, compress, hz, hgap _ (inv_pos.mpr hz)]
    · simp [compressedCharts, compress, hz]
  have hz (b : Bool) (s : ℂ) : twiceBank (compress (transferJump G v)) b s = 0 := by
    have he' : compress (transferJump G v) =
        compressedCharts G true v - compressedCharts G false v :=
      compress_sub (fun y ↦ G y true v) (fun y ↦ G y false v)
    have hsub := twiceBank_sub (h.chart true v (real_side _ _)).density
      (h.chart false v (real_side _ _)).density b s
    change twiceBank (compressedCharts G true v - compressedCharts G false v) b s =
      twiceBank (compressedCharts G true v) b s - twiceBank (compressedCharts G false v) b s at hsub
    rw [he', hsub, he, sub_self]
  rw [h.feedback hv, hz, hz, add_zero, mul_zero, add_zero]

/-- Exact absorptive row on the full physical interval in the upper energy range.
Both t and u contributions occur once. -/
theorem Family.high_absorption (h : Family F G μ C) {s t : ℝ} (hs : 4 ≤ s)
    (ht : t ∈ Icc (4 - s) 0) (hgap : ∀ y : ℝ, 0 < y → G y true s = G y false s) :
    ((upperTrace (reconstructedBanks (compressedCharts G)) s t).im : ℂ) =
      F s t + F s ((4 - s - t : ℝ) : ℂ) := by
  have hs₀ : 0 < s := by linarith
  have H := h.high_feedback hs₀ hgap t true true
  have hu := h.reconstruction
  rw [physical_tJump hu.2.2.1 (fun p hp ↦ (hu.2.2.2 p hp).1) hs ht,
    h.agree _ hs₀ true t (real_side _ _) (by simp [OnCut]; linarith [ht.2]),
    h.agree _ hs₀ true ((4 - t - s : ℝ) : ℂ) (real_side _ _) (by simp [OnCut]; linarith [ht.1]),
    show (4 : ℝ) - t - s = 4 - s - t by ring] at H
  exact mul_left_cancel₀ (by exact mul_ne_zero (by norm_num) Complex.I_ne_zero) H

/-- Both orientations and their normalizations for the double jump. -/
theorem Family.double_jump (h : Family F G μ C) {x v : ℝ} (hx : 0 < x) (hv : 0 < v)
    (c : Bool) :
    stJump (reconstructedBanks (compressedCharts G)) c (x, v) =
      (2 * Complex.I) * (transferJump G v x + transferJump G x v) := by
  have hsmul (B : Bank → Point → ℂ) (r : ℝ) (p : Point) :
      stJump (r • B) c p = (r : ℂ) * stJump B c p := by
    simp only [stJump, tJump, Pi.smul_apply, Complex.real_smul, mul_sub]
  rw [reconstructedBanks, hsmul, Complex.ofReal_inv, stJump_sixBanks]
  simp only [jumpBoth, h.jumpFirst_chart hx, h.jumpFirst_chart hv, transferJump]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-! ## Delayed support and the three feedback regions -/

/-- Real, twice-subtracted kernel K₂. -/
def realKernel (y t : ℝ) : ℝ := t ^ 2 / (y ^ 2 * (y - t))

/-- An energy cutoff independent of the transfer variable. -/
def Delayed (G : ℝ → Bool → ℂ → ℂ) (Y : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ Y → ∀ b z, OnSide b z → G y b z = 0

variable {Y : ℝ}

theorem Delayed.transfer_zero (hg : Delayed G Y) {y : ℝ} (hy : 0 < y) (hY : y ≤ Y)
    (v : ℝ) : transferJump G v y = 0 := by
  rw [transferJump, hg y hy hY true v (real_side _ _), hg y hy hY false v (real_side _ _),
    sub_self]

theorem OffSpectrum.of_gap (hf : ∀ y : ℝ, 0 < y → y ≤ Y → f y = 0) {r : ℝ} (hr : r < Y) :
    OffSpectrum (compress f) r := by
  have hs : tsupport (compress f) ⊆ {x : ℝ | 0 ≤ x ∧ x * Y ≤ 1} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_id).inter
      (isClosed_le (continuous_id.mul continuous_const) continuous_const))
    intro x hx
    by_cases h : 0 < x
    · refine ⟨h.le, le_of_not_gt fun hxy ↦ hx ?_⟩
      have hlt : x⁻¹ < Y := (inv_lt_iff_one_lt_mul₀ h).mpr (by linarith)
      simp [compress, h, hf _ (inv_pos.mpr h) hlt.le]
    · exact False.elim (hx (by simp [compress, h]))
  intro x hx he
  have hxr : x * r = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_one]
    exact (sub_eq_zero.mp he).symm
  have hx₀ : 0 < x := lt_of_le_of_ne (hs hx).1 (fun h ↦ by simp [← h] at hxr)
  apply not_lt_of_ge (hs hx).2
  simpa only [hxr] using mul_lt_mul_of_pos_left hr hx₀

theorem Family.transfer_density (h : Family F G μ C) (v : ℝ) :
    Density (compress (transferJump G v)) μ (4 * C + 4 * C) := by
  have hf := (h.chart true v (real_side _ _)).density
  have hg := (h.chart false v (real_side _ _)).density
  have he : compress (transferJump G v) =
      compressedCharts G true v - compressedCharts G false v :=
    compress_sub (fun y ↦ G y true v) (fun y ↦ G y false v)
  have hh : Regular (compressedCharts G true v - compressedCharts G false v) μ
      (4 * C + 4 * C) := by
    simpa [compressedCharts, sub_eq_add_neg] using hf.toRegular.add (hg.toRegular.smul (-1))
  rw [he]
  exact density_sub hf hg hh.nonneg hh.holder

/-- On the compact transfer support both energy kernels are evaluated strictly
below their first pole. Only the real transfer density on y > Y is required. -/
theorem Family.compact_feedback (h : Family F G μ C) (hg : Delayed G Y) (hY : 0 ≤ Y)
    {v x : ℝ} (hv : 0 < v) (hvY : v ≤ Y) (hx : x < Y) (hu : 4 - x - v < Y)
    (a c : Bool) (σ : ℝ → ℝ)
    (hσ : ∀ y > Y, transferJump G v y = (2 * Complex.I) * (σ y : ℂ)) :
    tJump (reconstructedBanks (compressedCharts G)) a c (x, v) =
      (2 * Complex.I) * ((Real.pi⁻¹ * ∫ y in Ioi Y, σ y *
        (realKernel y x + realKernel y (4 - x - v)) : ℝ) : ℂ) := by
  have hd := h.transfer_density v
  have hlow (y : ℝ) (hy : 0 < y) (hyY : y ≤ Y) := hg.transfer_zero hy hyY v
  have h₁ := OffSpectrum.of_gap hlow hx
  have h₂ := OffSpectrum.of_gap hlow hu
  have hi := hd.integrable_of_offSpectrum h₁
  have hj := hd.integrable_of_offSpectrum h₂
  let g := fun y ↦ energyIntegrand (transferJump G v) x y +
    energyIntegrand (transferJump G v) ((4 - x - v : ℝ) : ℂ) y
  have he : (∫ y in Ioi 0, g y) = ∫ y in Ioi Y, g y := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi hY) ?_
    intro y hy
    simp [g, energyIntegrand, hlow y hy.1 (le_of_not_gt hy.2)]
  have hres : (∫ y in Ioi Y, g y) =
      (2 * Complex.I) * ((∫ y in Ioi Y, σ y *
        (realKernel y x + realKernel y (4 - x - v)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ ?_)
    simp only [g, energyIntegrand, realKernel, hσ y hy, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub]
    ring
  rw [h.feedback hv, hg v hv hvY a x (real_side _ _),
    hg v hv hvY c ((4 - x - v : ℝ) : ℂ) (real_side _ _), add_zero, mul_zero, zero_add,
    hd.agree_of_offSpectrum a h₁, hd.agree_of_offSpectrum c h₂,
    hd.energy_of_offSpectrum h₁, hd.energy_of_offSpectrum h₂,
    ← integral_add hi hj, he, hres, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- The discontinuity is zero in a gap of both spectra. -/
theorem Family.gap_feedback (h : Family F G μ C) (hg : Delayed G Y)
    {v : ℝ} (hv : 0 < v) (hvY : v ≤ Y) (hgap : ∀ y > 0, G y true v = G y false v)
    (x : ℝ) (a c : Bool) :
    tJump (reconstructedBanks (compressedCharts G)) a c (x, v) = 0 := by
  rw [h.high_feedback hv hgap, hg v hv hvY a x (real_side _ _),
    hg v hv hvY c ((4 - x - v : ℝ) : ℂ) (real_side _ _), add_zero, mul_zero]

/-- Compact-energy absorption on the entire physical transfer interval. -/
theorem Family.compact_absorption (h : Family F G μ C) (hg : Delayed G Y)
    {s t : ℝ} (hs : 4 ≤ s) (hsY : s ≤ Y) (ht : t ∈ Icc (4 - s) 0)
    (σ : ℝ → ℝ → ℝ) (hσ : ∀ y > Y, transferJump G s y = (2 * Complex.I) * (σ y s : ℂ)) :
    (upperTrace (reconstructedBanks (compressedCharts G)) s t).im =
      Real.pi⁻¹ * ∫ y in Ioi Y, σ y s * (realKernel y t + realKernel y (4 - s - t)) := by
  have hu := h.reconstruction
  have he := h.compact_feedback hg (by linarith) (by linarith : 0 < s) hsY
    (by linarith [ht.2] : t < Y) (by linarith [ht.1]) true true (fun y ↦ σ y s) hσ
  rw [physical_tJump hu.2.2.1 (fun p hp ↦ (hu.2.2.2 p hp).1) hs ht,
    show (4 : ℝ) - t - s = 4 - s - t by ring] at he
  exact Complex.ofReal_injective (mul_left_cancel₀
    (mul_ne_zero (by norm_num) Complex.I_ne_zero) he)

/-- A normalized Cauchy transfer row has precisely the required jump. -/
theorem transferJump_cauchy {η : ℝ → ℂ} (hη : Regular η μ C) (y v : ℝ)
    (hG : ∀ b, G y b v = (Real.pi : ℂ)⁻¹ * bank η b v) :
    transferJump G v y = (2 * Complex.I) * η v := by
  rw [transferJump, hG true, hG false, ← mul_sub, hη.bank_jump, smul_eq_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The two orientations reduce to a single light density in the disjoint
spectral rectangle. -/
theorem Family.light_double_jump (h : Family F G μ C) (hg : Delayed G Y)
    {x v : ℝ} (hx : 0 < x) (hxY : x ≤ Y) (hv : 0 < v) (c : Bool) {η : ℂ}
    (hη : transferJump G x v = (2 * Complex.I) * η) :
    stJump (reconstructedBanks (compressedCharts G)) c (x, v) = (2 * Complex.I) ^ 2 * η := by
  rw [h.double_jump hx hv, hg.transfer_zero hx hxY, zero_add, hη, sq, ← mul_assoc]

/-!
## A one-time interpolation for analytic continuation

If the only desired output is the analytic block, separate Hölder bounds are
enough. This conversion halves the exponent. It is independent of any iterative
norm bound, where losing the exponent on each application would be invalid.
-/

namespace TailEstimate

/-- A superlinear envelope of arbitrary order P below two may be used by
decreasing the common Hölder exponent once. -/
theorem of_log_power {P α : ℝ} (hμ : 0 < μ) (hμ' : μ < 1) (hp : P ≤ 2 - μ)
    (hα : μ ≤ α) (hC : 0 ≤ C)
    (hlow : ∀ y : ℝ, 0 < y → y < 4 → f y = 0)
    (hsize : ∀ y : ℝ, 1 ≤ y → ‖f y‖ ≤ C * y ^ P)
    (hrel : ∀ y : ℝ, 1 ≤ y → ∀ w : ℝ, y ≤ w → w ≤ 2 * y →
      dist (f w) (f y) ≤ C * y ^ P * (Real.log (w / y)) ^ α) :
    TailEstimate f μ C := by
  refine ⟨hμ, hμ', hC, hlow, ?_, ?_⟩
  · intro y hy
    rcases le_or_gt 1 y with h | h
    · exact (hsize y h).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h hp) hC)
    · rw [hlow y hy (by linarith), norm_zero]
      positivity
  intro y hy w hyw hw
  have hw₀ := hy.trans_le hyw
  have hl := Real.log_nonneg ((one_le_div hy).mpr hyw)
  rcases le_or_gt 1 y with h | h
  · have hu : Real.log (w / y) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (div_pos hw₀ hy)).trans
        (by linarith [(div_le_iff₀ hy).mpr hw])
    exact (hrel y h w hyw hw).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hp) hC)
        (Real.rpow_le_rpow_of_exponent_ge' hl hu hμ.le hα) (by positivity) (by positivity))
  · rw [hlow y hy (by linarith), hlow w hw₀ (by linarith), dist_self]
    positivity

theorem lower (h : TailEstimate f μ C) {ν : ℝ} (hν : 0 < ν) (hle : ν ≤ μ) :
    TailEstimate f ν C :=
  of_log_power hν (hle.trans_lt h.lt_one) (sub_le_sub_left hle _) hle h.nonneg h.low
    (fun y hy ↦ h.size y (zero_lt_one.trans_le hy))
    (fun y hy ↦ h.relative y (zero_lt_one.trans_le hy))

private theorem interpolate {a b X M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hμ : 0 < μ) (h₁ : X ≤ M * a ^ μ) (h₂ : X ≤ M * b ^ μ) :
    X ≤ M * a ^ (μ / 2) * b ^ (μ / 2) := by
  have he (x : ℝ) (hx : 0 ≤ x) : x ^ μ = x ^ (μ / 2) * x ^ (μ / 2) := by
    rw [← Real.rpow_add_of_nonneg hx (half_pos hμ).le (half_pos hμ).le, add_halves]
  rw [mul_assoc]
  rcases le_total a b with h | h
  · refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [he a ha]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha h (half_pos hμ).le) (by positivity)
  · refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [he b hb]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb h (half_pos hμ).le) (by positivity)

/-- Turn a pointwise transfer estimate into a dyadic mixed estimate by comparing
the two bounds for the same rectangular increment. -/
theorem difference {g : ℝ → ℂ} {L d : ℝ} (hf : TailEstimate f μ C)
    (hg : TailEstimate g μ C) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hΔ : ∀ y : ℝ, 1 ≤ y → dist (f y) (g y) ≤ L * y ^ (2 - μ) * d ^ μ) :
    TailEstimate (fun y ↦ f y - g y) (μ / 2) ((2 * C + 5 * L) * d ^ (μ / 2)) := by
  have hp := hf.pos
  have hu := hf.lt_one
  have hc := hf.nonneg
  have hhalf := half_pos hp
  refine of_log_power (P := 2 - μ) (α := μ / 2) hhalf (by linarith) (by linarith)
    le_rfl (by positivity) (fun y hy h ↦ by simp [hf.low y hy h, hg.low y hy h]) ?_ ?_
  · intro y hy
    have hy₀ := zero_lt_one.trans_le hy
    have h₁ := hΔ y hy
    have h₂ := (dist_le_norm_add_norm _ _).trans
      (add_le_add (hf.size y hy₀) (hg.size y hy₀))
    have hM : 0 ≤ (2 * C + 5 * L) * y ^ (2 - μ) := by positivity
    rw [← dist_eq_norm, mul_right_comm]
    have h₃ : dist (f y) (g y) ≤ (2 * C + 5 * L) * y ^ (2 - μ) * d ^ μ :=
      h₁.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
    have h₄ : dist (f y) (g y) ≤ (2 * C + 5 * L) * y ^ (2 - μ) * (1 : ℝ) ^ μ := by
      rw [Real.one_rpow, mul_one]
      rw [← two_mul, ← mul_assoc] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    simpa using interpolate hd zero_le_one hM hp h₃ h₄
  intro y hy w hyw hw
  have hy₀ := zero_lt_one.trans_le hy
  have hl := Real.log_nonneg ((one_le_div hy₀).mpr hyw)
  have hM : 0 ≤ (2 * C + 5 * L) * y ^ (2 - μ) := by positivity
  rw [mul_right_comm (2 * C + 5 * L)]
  apply interpolate hd hl hM hp
  · have hs : w ^ (2 - μ) ≤ 4 * y ^ (2 - μ) := by
      calc
        _ ≤ (2 * y) ^ (2 - μ) :=
          Real.rpow_le_rpow (hy₀.le.trans hyw) hw (by linarith)
        _ = (2 : ℝ) ^ (2 - μ) * y ^ (2 - μ) := Real.mul_rpow (by norm_num) hy₀.le
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by linarith : 2 - μ ≤ 2)).trans_eq (by rw [Real.rpow_two]; norm_num))
          (by positivity)
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    refine (add_le_add (hΔ w (hy.trans hyw)) (hΔ y hy)).trans ?_
    rw [← add_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (add_le_add_left hs _) hL).trans
        (by linarith only [show 0 ≤ C * y ^ (2 - μ) by positivity])) (by positivity)
  · refine (dist_sub_sub_le _ _ _ _).trans
      ((add_le_add (hf.relative _ hy₀ w hyw hw) (hg.relative _ hy₀ w hyw hw)).trans ?_)
    rw [← two_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) (by positivity)

end TailEstimate

/-- Convenience constructor for the analytic continuation step when a fixed
spectral input is supplied via separate estimates. No iterative assertion. -/
theorem Family.ofSeparate
    (hhol : ∀ y : ℝ, 0 < y → DifferentiableOn ℂ (F y) {z | ¬ OnCut z})
    (hreal : ∀ y : ℝ, 0 < y → ∀ z, ¬ OnCut z → F y (star z) = star (F y z))
    (hag : ∀ y : ℝ, 0 < y → ∀ b z, OnSide b z → ¬ OnCut z → G y b z = F y z)
    (hch : ∀ b z, OnSide b z → TailEstimate (fun y ↦ G y b z) μ C)
    (hpt : ∀ b (K : Set ℂ), K ⊆ {z | OnSide b z} → IsCompact K →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ K, ∀ t' ∈ K, ∀ y : ℝ, 1 ≤ y →
        dist (G y b t) (G y b t') ≤ L * y ^ (2 - μ) * dist t t' ^ μ) :
    Family F G (μ / 2) C := by
  have h := hch true 0 (side_of_real _ rfl)
  have hc := h.nonneg
  refine ⟨hhol, hreal, hag, fun b z hz ↦
    (hch b z hz).lower (half_pos h.pos) (half_le_self h.pos.le), ?_⟩
  intro b K hK hk
  obtain ⟨L, hL, hΔ⟩ := hpt b K hK hk
  exact ⟨2 * C + 5 * L, by positivity, fun t ht t' ht' ↦
    (hch b t (hK ht)).difference (hch b t' (hK ht')) hL dist_nonneg (hΔ t ht t' ht')⟩

end Froissart.Reconstruction
