module

public import Froissart.BoundaryDensity
public import Froissart.EllipseIntegrated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Crossing cancellation in compactified energy

Let f(x) = x² E(1/x). At a transfer away from the cuts, a better energy
exponent permits the factorization f(x) = x g(x). The Cauchy transform of g
then needs only one subtraction. The two orientations have the same linear
part, and pairing them leaves the sum of their energies, 4 minus the transfer.
-/

@[expose] public section

noncomputable section

namespace Froissart.Reconstruction

open Set Filter MeasureTheory Froissart.Cauchy
open scoped Real Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {f g : ℝ → ℂ} {μ δ C D : ℝ}

/-- An algebraic identity for ordinary Cauchy transforms away from the axis. -/
private theorem transform_mul_id (hg : Integrable g) (hfg : ∀ x, f x = (x : ℂ) * g x)
    {z : ℂ} (hz : z.im ≠ 0) :
    transform f z = (∫ x, g x) + z * transform g z := by
  have hi : Integrable fun x => kernel z x * g x := integrable_kernel_smul hg hz
  change (∫ x, kernel z x * f x) = (∫ x, g x) + z * ∫ x, kernel z x * g x
  rw [← integral_const_mul, ← integral_add hg (hi.const_mul z)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [hfg, kernel]
    field_simp [denom_ne hz x]
    <;> ring

/-- Multiplication by the coordinate commutes with the lip limit after the
explicit constant term is separated. No principal-value convention is needed. -/
theorem bank_mul_id (hf : Regular f μ C) (hg : Regular g δ D)
    (hfg : ∀ x, f x = (x : ℂ) * g x) {b : Bool} {z : ℂ} (hz : OnSide b z) :
    bank f b z = (∫ x, g x) + z * bank g b z := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (side_closure b hz)
  have hid : Tendsto (fun u : ℂ => u) (𝓝[openHalf b] z) (𝓝 z) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hf.limit b hz) ?_
  refine (tendsto_const_nhds.add (hid.mul (hg.limit b hz))).congr' ?_
  exact eventually_mem_nhdsWithin.mono fun u hu =>
    (transform_mul_id hg.integral hfg (openHalf_nonreal hu)).symm

/-- The second subtraction becomes a first subtraction for a raised profile. -/
theorem twiceBank_mul_id (hf : Regular f μ C) (hg : Regular g δ D)
    (hfg : ∀ x, f x = (x : ℂ) * g x) {b : Bool} {z : ℂ} (hz : OnSide b z) :
    twiceBank f b z = -z * bank g (!b) z⁻¹ := by
  rw [twiceBank, bank_mul_id hf hg hfg (side_of_real _ rfl),
    bank_mul_id hf hg hfg (side_inv hz)]
  by_cases hn : z = 0
  · simp [hn]
  field_simp
  ring

/-- The reciprocal endpoint value is controlled by the same constant
as the one-sided Hölder seminorm. -/
theorem Density.norm_transform_zero_le (hg : Density g δ D) :
    ‖transform g 0‖ ≤ factor δ * D := by
  have hi : ‖∫ x, kernel 0 x * g x‖ ≤ ∫ x, majorant δ D x :=
    norm_integral_le_of_norm_le (majorant_integrable hg.pos hg.lt_one D)
      (Eventually.of_forall fun x => hg.norm_kernel_mul_le (by simp) x)
  simp only [majorant, integral_const_mul] at hi
  change ‖∫ x, kernel 0 x * g x‖ ≤ _
  unfold factor
  linarith only [hi, norm_nonneg (∫ x, kernel 0 x * g x)]

/-- The linear term is identical for either bank, because the reciprocal
endpoint has no jump. The remainder loses one power of the energy. -/
theorem twiceBank_add_linear_le (hf : Regular f μ C) (hg : Density g δ D)
    (hfg : ∀ x, f x = (x : ℂ) * g x) {b : Bool} {z : ℂ} (hz : OnSide b z) :
    ‖twiceBank f b z + z * transform g 0‖ ≤ factor δ * D * ‖z‖ ^ (1 - δ) := by
  rw [twiceBank_mul_id hf hg.toRegular hfg hz,
    show -z * bank g (!b) z⁻¹ + z * transform g 0 =
      z * (transform g 0 - bank g (!b) z⁻¹) by ring, norm_mul]
  by_cases hn : z = 0
  · rw [hn, norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (factor_nonneg _) hg.nonneg) (Real.rpow_nonneg (le_refl (0:ℝ)) _)
  have h := hg.toRegular.bank_holder (!b) 0 (side_of_real _ rfl) z⁻¹ (side_inv hz)
  rw [hg.bank_zero, dist_eq_norm, dist_zero_left, norm_inv] at h
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  rw [Real.inv_rpow (norm_nonneg _), Real.rpow_sub (norm_pos_iff.mpr hn), Real.rpow_one]
  ring

/-- Local condition at a single complex transfer. The raised profile has
positive decay exponent 1−p at zero and a cubic transfer weight. -/
def LocalizedRow (f : ℝ → ℂ) (p K : ℝ) (t : ℂ) : Prop :=
  ∃ g : ℝ → ℂ, Density g (1 - p) (K / (1 + ‖t‖) ^ 3) ∧ ∀ x, f x = (x : ℂ) * g x

theorem directPair_bound (hf : Regular f μ C) {s p K : ℝ} {t u : ℂ} (hs : 1 ≤ s)
    (hK : 0 ≤ K) (hu : ‖u‖ ≤ s) (he : (s : ℂ) + u = 4 - t) (hrow : LocalizedRow f p K t)
    (a : Bool) {b : Bool} (hb : OnSide b u) :
    ‖twiceBank f a s + twiceBank f b u‖ ≤
      6 * factor (1 - p) * K * s ^ p * (1 / (1 + ‖t‖) ^ 2) := by
  obtain ⟨g, hg, hfg⟩ := hrow
  let d := factor (1 - p) * (K / (1 + ‖t‖) ^ 3)
  have hδ := hg.lt_one
  have hp : 0 ≤ p := by linarith
  have hs₀ := zero_lt_one.trans_le hs
  have hd : 0 ≤ d := mul_nonneg (factor_nonneg _) hg.nonneg
  have h₁ : ‖twiceBank f a s + (s : ℂ) * transform g 0‖ ≤ d * s ^ p := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg hs₀.le, sub_sub_cancel] using
      twiceBank_add_linear_le hf hg hfg (real_side a s)
  have h₂ : ‖twiceBank f b u + u * transform g 0‖ ≤ d * s ^ p := by
    have h := twiceBank_add_linear_le hf hg hfg hb
    rw [sub_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hu hp) hd)
  have h₃ : ‖(4 - t) * transform g 0‖ ≤ (4 + ‖t‖) * d := by
    rw [norm_mul]
    exact mul_le_mul (by simpa only [Complex.norm_ofNat] using norm_sub_le (4 : ℂ) t)
      hg.norm_transform_zero_le (norm_nonneg _) (by positivity)
  have hx : 1 ≤ s ^ p := Real.one_le_rpow hs hp
  calc
    _ = ‖(twiceBank f a s + (s : ℂ) * transform g 0) + (twiceBank f b u + u * transform g 0)
          - (4 - t) * transform g 0‖ := by rw [← he]; congr 1; ring
    _ ≤ (d * s ^ p + d * s ^ p) + (4 + ‖t‖) * d :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
    _ ≤ 6 * d * s ^ p * (1 + ‖t‖) := by
      have h₄ := le_mul_of_one_le_right hd hx
      have h₅ := mul_le_mul_of_nonneg_left h₄ (norm_nonneg t)
      linarith only [h₄, h₅, mul_nonneg (norm_nonneg t) hd]
    _ = _ := by unfold d; field_simp

theorem crossedTerm_bound {s K : ℝ} {t : ℂ} {b : Bool} (hs : 1 ≤ s)
    (ht : ‖t‖ ≤ s) (hb : OnSide b t) (h : Density f μ (K / s ^ 3)) :
    ‖twiceBank f b t‖ ≤ factor μ * K / s := by
  have hs₀ := zero_lt_one.trans_le hs
  have he : ‖t‖ ^ (2 - μ) ≤ s ^ (2 : ℕ) := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow (norm_nonneg _) ht (by linarith [h.lt_one] : 0 ≤ 2 - μ)).trans
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith [h.pos]))
  exact (h.norm_twiceBank_le hb).trans
    ((mul_le_mul_of_nonneg_left he (mul_nonneg (factor_nonneg _) h.nonneg)).trans_eq
      (by field_simp))

/-- The hypotheses for one localized profile in the original energy variable.
The factor 16 accounts for raising the density and changing variables. -/
theorem localizedRow_compress {p K : ℝ} {t : ℂ} (hp : 0 < p) (hp' : p < 1) (hK : 0 ≤ K)
    (hlow : ∀ y : ℝ, 0 < y → y < 4 → f y = 0)
    (hsz : ∀ y : ℝ, 0 < y → ‖f y‖ ≤ K / (1 + ‖t‖) ^ 3 / 16 * y ^ p)
    (hrel : ∀ y : ℝ, 0 < y → ∀ w : ℝ, y ≤ w → w ≤ 2 * y →
      dist (f w) (f y) ≤ K / (1 + ‖t‖) ^ 3 / 16 * y ^ p * (Real.log (w / y)) ^ (1 - p)) :
    LocalizedRow (compress f) p K t := by
  refine ⟨compress (fun y ↦ (y : ℂ) * f y), ?_, mul_compress_raised f⟩
  rw [show K / (1 + ‖t‖) ^ 3 = 4 * (4 * (K / (1 + ‖t‖) ^ 3 / 16)) by ring]
  exact (TailEstimate.raised (sub_pos.mpr hp') (by linarith) (by positivity) hlow
    (by simpa only [sub_sub_cancel] using hsz) (by simpa only [sub_sub_cancel] using hrel)).density

/-- A sufficient condition on the two-subtraction profile for the crossed terms. -/
theorem density_compress_crossed {s K : ℝ} (h : TailEstimate f μ (K / s ^ 3 / 4)) :
    Density (compress f) μ (K / s ^ 3) := by
  have he := h.density
  rwa [show 4 * (K / s ^ 3 / 4) = K / s ^ 3 by ring] at he

/-- The matched filter is used only in two regions, the left half-plane
up to the vertex and the upper lip at the real energy. A single estimate
with the same exponent covers both regions. -/
structure TransferEstimate (f : ℝ → ℂ) (p K : ℝ) (z : ℂ) : Prop where
  low : ∀ y : ℝ, 0 < y → y < 4 → f y = 0
  size : ∀ y : ℝ, 0 < y → ‖f y‖ ≤ K * y ^ p / (1 + ‖z‖) ^ 3
  relative : ∀ y : ℝ, 0 < y → ∀ w : ℝ, y ≤ w → w ≤ 2 * y →
    dist (f w) (f y) ≤ K * y ^ p / (1 + ‖z‖) ^ 3 * (Real.log (w / y)) ^ (1 - p)

theorem TransferEstimate.localized {p K : ℝ} {t : ℂ} (h : TransferEstimate f p K t)
    (hp : 0 < p) (hp' : p < 1) (hK : 0 ≤ K) :
    LocalizedRow (compress f) p (16 * K) t := by
  refine localizedRow_compress hp hp' (by positivity) h.low (fun y hy => ?_)
    (fun y hy w hw hw' => ?_)
  · exact (h.size y hy).trans_eq (by ring)
  · exact (h.relative y hy w hw hw').trans_eq (by ring)

/-- On the direct-energy lip, an unraised estimate suffices. At y below 1
both y and the adjacent argument w lie below the support. -/
theorem TransferEstimate.crossed {p K s : ℝ} (h : TransferEstimate f p K s)
    (hp : 0 < p) (hp' : p < 1) (hK : 0 ≤ K) (hs : 0 < s) :
    Density (compress f) (1 - p) (16 * K / s ^ 3) := by
  have hcoef : K / (1 + ‖(s : ℂ)‖) ^ 3 ≤ 16 * K / s ^ 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
    refine (div_le_div_of_nonneg_left hK (by positivity : 0 < s ^ 3)
      (pow_le_pow_left₀ hs.le (le_add_of_nonneg_left zero_le_one) 3)).trans ?_
    rw [show 16 * K / s ^ 3 / 4 = 4 * (K / s ^ 3) by ring]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hpromote (y : ℝ) (hy : 1 ≤ y) :
      K * y ^ p / (1 + ‖(s : ℂ)‖) ^ 3 ≤ 16 * K / s ^ 3 / 4 * y ^ (2 - (1 - p)) := by
    rw [mul_div_right_comm]
    exact mul_le_mul hcoef (Real.rpow_le_rpow_of_exponent_le hy (by linarith))
      (Real.rpow_nonneg (zero_le_one.trans hy) _) (by positivity)
  apply density_compress_crossed
  refine ⟨sub_pos.mpr hp', by linarith, by positivity, h.low, ?_, ?_⟩
  · intro y hy
    rcases le_or_gt 1 y with h₁|h₁
    · exact (h.size y hy).trans (hpromote y h₁)
    rw [h.low y hy (by linarith), norm_zero]
    positivity
  · intro y hy w hw hw'
    have hlog := Real.rpow_nonneg (Real.log_nonneg ((one_le_div hy).mpr hw)) (1 - p)
    rcases le_or_gt 1 y with h₁|h₁
    · exact (h.relative y hy w hw hw').trans (mul_le_mul_of_nonneg_right (hpromote y h₁) hlog)
    rw [h.low w (hy.trans_le hw) (by linarith), h.low y hy (by linarith), dist_self]
    exact mul_nonneg (by positivity) hlog

/-- Dependence of the pointwise transfer bound on the Hölder constants. -/
def reconstructionCost (μ p K : ℝ) : ℝ := (6 * factor (1 - p) + 2 * factor μ) * K

theorem reconstructionCost_nonneg (μ p : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ reconstructionCost μ p K :=
  mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (factor_nonneg _))
    (mul_nonneg (by norm_num) (factor_nonneg _))) hK

variable {R : ℂ → ℝ → ℂ} {E : Bool → ℂ → ℝ → ℂ}

namespace Rows

/-- Exact regrouping of the six oriented terms on the contour. The transfer
signs come from their actual imaginary parts. The direct energy always uses
the prescribed upper lip. -/
theorem bankSlice_eq (h : Rows R E μ C) {s : ℝ} {t u : ℂ}
    (he : 4 - (s : ℂ) - t = u) (ht : ¬ OnCut t) (hu : ¬ OnCut u) :
    bankSlice (reconstructedBanks E) (fun _ => true) s t =
      π⁻¹ • ((twiceBank (R t) true s + twiceBank (R t) (chartSign true u) u) +
        (twiceBank (R u) true s + twiceBank (R u) (chartSign true t) t) +
        (twiceBank (E true s) (chartSign true t) t + twiceBank (E true s) (chartSign true u) u)) := by
  have hs' := chartSign_of_onSide (real_side true s)
  have ht' := h.agree _ _ (onSide_chartSign true t) ht
  have hu' := h.agree _ _ (onSide_chartSign true u) hu
  simp only [bankSlice, reconstructedBanks, Pi.smul_apply, sixBanks, pairBank,
    pairCoordinates, coordinate, orientedChart, he, hs', ht', hu']
  congr 1
  ring

theorem norm_bankSlice_le (h : Rows R E μ C) {s p K ν : ℝ} {t u : ℂ}
    (hs : 1 ≤ s) (hK : 0 ≤ K) (he : 4 - (s : ℂ) - t = u)
    (ht : ¬ OnCut t) (hu : ¬ OnCut u) (hnt : ‖t‖ ≤ s) (hnu : ‖u‖ ≤ s)
    (htR : LocalizedRow (R t) p K t) (huR : LocalizedRow (R u) p K u)
    (hX : Density (E true s) ν (K / s ^ 3)) :
    ‖bankSlice (reconstructedBanks E) (fun _ => true) s t‖ ≤
      reconstructionCost ν p K * (s ^ p * endpointEnvelope 2 s t + 1 / s) := by
  have hs₀ := zero_lt_one.trans_le hs
  have h₁ := directPair_bound (h.row ht).toRegular hs hK hnu (by rw [← he]; ring)
    htR true (onSide_chartSign true u)
  have h₂ := directPair_bound (h.row hu).toRegular hs hK hnt (by rw [← he]; ring)
    huR true (onSide_chartSign true t)
  have h₃ := crossedTerm_bound hs hnt (onSide_chartSign true t) hX
  have h₄ := crossedTerm_bound hs hnu (onSide_chartSign true u) hX
  have hπ : ‖π⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  rw [h.bankSlice_eq he ht hu, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hπ).trans ?_
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    ((norm_add_le _ _).trans (add_le_add h₃ h₄))).trans ?_)
  have hP := factor_nonneg (1 - p)
  have hν := factor_nonneg ν
  calc
    _ = 6 * factor (1 - p) * K * (s ^ p * endpointEnvelope 2 s t) +
        2 * factor ν * K * (1 / s) := by
      rw [endpointEnvelope, he]
      ring
    _ ≤ _ := by
      rw [mul_add (reconstructionCost ν p K)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hK)
        (by unfold endpointEnvelope; positivity)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hK) (by positivity))

/-- It suffices to estimate the raised profiles throughout the left half-plane
up to the chosen vertex and the unraised profile at the direct energy. -/
theorem norm_ellipse_le (h : Rows R E μ C) {s r p K ν : ℝ}
    (hs : 4 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4) (hK : 0 ≤ K)
    (hR : ∀ t : ℂ, t.re ≤ ellipseVertex s r → LocalizedRow (R t) p K t)
    (hX : Density (E true s) ν (K / s ^ 3)) (θ : ℝ) :
    ‖bankSlice (reconstructedBanks E) (fun _ => true) s (ellipseTransfer s r θ)‖ ≤
      reconstructionCost ν p K * (s ^ p * endpointEnvelope 2 s (ellipseTransfer s r θ) + 1 / s) := by
  have hr₀ := zero_lt_one.trans hr
  have hz := (ellipseRadius_ellipsePath hr₀ θ).le
  have hd := mapsTo_transferOfCos hs hv hz
  have hv' := ellipseVertex_bound hs hz
  have hn := ellipseTransfer_bounds hs hr₀ hv.le θ
  exact h.norm_bankSlice_le (by linarith) hK rfl hd.1 hd.2 hn.1 hn.2.1 (hR _ hv'.1) (hR _ hv'.2) hX

/-- Passage from estimates on the two density profiles to an
estimate on the actual contour mass of the six-term correction. -/
theorem contourMass_le (h : Rows R E μ C) {s r p K ν : ℝ}
    (hs : 16 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4) (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hR : ∀ t : ℂ, t.re ≤ ellipseVertex s r → LocalizedRow (R t) p K t)
    (hX : Density (E true s) ν (K / s ^ 3)) :
    contourMass (reconstructedBanks E) s r ≤ reconstructionCost ν p K *
      ((4 * π ^ 2 + 18 * π) * Real.log s * s ^ p) := by
  have hcost := reconstructionCost_nonneg ν p hK
  refine contourMass_le_localized h.reconstruct.boundary h.reconstruct.holomorphic hs hr hv hp
    hcost (fun θ _ => ?_)
  exact (h.norm_ellipse_le (by linarith) hr hv hK hR hX θ).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (le_add_of_nonneg_right (by unfold endpointEnvelope; positivity)) le_rfl) hcost)

end Rows

end Froissart.Reconstruction
