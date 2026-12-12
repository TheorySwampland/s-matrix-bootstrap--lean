module

public import Froissart.EllipseDensity
public import Froissart.ScalarOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contour mass of the sum of the reconstructed and compact corrections

The single-spectrum term is the actual scalar channel lift. The only extra
size input is its source norm. The double-spectrum term is the six-term
crossing reconstruction of the same family used for all its banks.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Set
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Scalar.Window

variable (D : Window)

def traceDecay : ℝ := (2 + 2 * D.stop) * D.channelBound

theorem traceDecay_nonneg : 0 ≤ D.traceDecay := by
  have h₀ : 0 ≤ D.stop := by linarith [D.hH, D.stop_le]
  exact mul_nonneg (by positivity) D.channelBound_nonneg

theorem lips_decay (Z : D.Data) (b : Bool) (z : ℂ) :
    ‖D.lips Z b z‖ ≤ D.traceDecay * ‖Z‖ / (1 + ‖z‖) := by
  have h₀ : 0 ≤ D.stop := by linarith [D.hH, D.stop_le]
  have h : tsupport (D.density Z) ⊆ Icc (-D.stop) D.stop :=
    (D.density_support Z).trans (Icc_subset_Icc (by linarith) le_rfl)
  refine ((D.regular Z).bank_decay h₀ h b z).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [traceDecay, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl (D.density_mass Z)).trans_eq
    (by unfold channelBound; ring)) (by positivity)

theorem norm_trace_slice_le (Z : D.Data) {s : ℝ} (hs : 0 < s) (t : ℂ) :
    ‖bankSlice (D.trace Z) (fun _ => true) s t‖ ≤
      D.traceDecay * ‖Z‖ * (endpointEnvelope 1 s t + 1 / s) :=
  norm_channelBanks_le (D.lips_decay Z true) (mul_nonneg D.traceDecay_nonneg (norm_nonneg Z)) hs t

theorem contourMass_trace_le (Z : D.Data) {s r : ℝ}
    (hs : 16 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4) :
    contourMass (D.trace Z) s r ≤ D.traceDecay * ‖Z‖ * ((4 * π ^ 2 + 18 * π) * Real.log s) :=
  contourMass_channelBanks_le (D.analyticBlock Z) (D.lips_decay Z true)
    (mul_nonneg D.traceDecay_nonneg (norm_nonneg Z)) hs hr hv

end Scalar.Window

namespace Reconstruction

variable {R : ℂ → ℝ → ℂ} {E : Bool → ℂ → ℝ → ℂ} {μ C : ℝ}

/-- Linear dependence on the two source bounds before the explicit logarithm. -/
def correctionCost (D : Scalar.Window) (μ p K L : ℝ) : ℝ :=
  (reconstructionCost μ p K + D.traceDecay * L) * (4 * π ^ 2 + 18 * π)

theorem correctionCost_nonneg (D : Scalar.Window) (μ p : ℝ) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) : 0 ≤ correctionCost D μ p K L :=
  mul_nonneg (add_nonneg (reconstructionCost_nonneg μ p hK)
    (mul_nonneg D.traceDecay_nonneg hL)) (by positivity)

/-- Integrated bound for the simultaneous scalar and double-spectrum lift. -/
theorem Rows.correction_mass (h : Rows R E μ C) (D : Scalar.Window) (Z : D.Data)
    {s r p K ν : ℝ} (hs : 16 ≤ s) (hr : 1 < r) (hv : ellipseVertex s r < 4)
    (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hR : ∀ t : ℂ, t.re ≤ ellipseVertex s r → LocalizedRow (R t) p K t)
    (hX : Density (E true s) ν (K / s ^ 3)) :
    contourMass (reconstructedBanks E + D.trace Z) s r ≤
      (reconstructionCost ν p K + D.traceDecay * ‖Z‖) *
        ((4 * π ^ 2 + 18 * π) * Real.log s * s ^ p) := by
  have hs₄ : 4 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  have hA := reconstructionCost_nonneg ν p hK
  have hB := mul_nonneg D.traceDecay_nonneg (norm_nonneg Z)
  have hZ := (D.analyticBlock Z).mono (show 0 ≤ 2 - μ by linarith [h.lt_one])
  have hsum := h.reconstruct.add hZ
  refine contourMass_le_localized hsum.boundary hsum.holomorphic hs hr hv hp
    (add_nonneg hA hB) (fun θ _ => ?_)
  let t := ellipseTransfer s r θ
  have h₁ := h.norm_ellipse_le hs₄ hr hv hK hR hX θ
  have h₂ := D.norm_trace_slice_le Z hs₀ t
  change ‖bankSlice (reconstructedBanks E) (fun _ => true) s t +
      bankSlice (D.trace Z) (fun _ => true) s t‖ ≤ _
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add
      (le_add_of_nonneg_right (by unfold endpointEnvelope; positivity)) le_rfl) hA))
    (h₂.trans (mul_le_mul_of_nonneg_left (add_le_add
      (le_add_of_nonneg_left (by unfold endpointEnvelope; positivity)) le_rfl) hB)))

/-- A common source scale ε²(log s)^M yields the contour-mass hypothesis
of the all-spin comparison, with exactly one additional logarithm. -/
theorem Rows.correction_contourMass (h : Rows R E μ C) (D : Scalar.Window) (Z : D.Data)
    {s τ p K L M ε ν : ℝ} (hs : 16 ≤ s) (hτ : 0 < τ) (hv : τ < 4)
    (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hR : ∀ t : ℂ, t.re ≤ τ → LocalizedRow (R t) p (K * ε ^ 2 * Real.log s ^ M) t)
    (hX : Density (E true s) ν (K * ε ^ 2 * Real.log s ^ M / s ^ 3))
    (hZ : ‖Z‖ ≤ L * ε ^ 2 * Real.log s ^ M) :
    contourMass (reconstructedBanks E + D.trace Z) s (ellipseScale s τ) ≤
      correctionCost D ν p K L * ε ^ 2 * Real.log s ^ (M + 1) * s ^ p := by
  have hs₄ : 4 < s := by linarith
  have hs₀ : 0 < s := by linarith
  have hl := Real.log_pos (by linarith : 1 < s)
  have he := ellipseVertex_ellipseScale hs₄ hτ.le
  have hmass := h.correction_mass D Z hs (one_lt_ellipseScale hs₄ hτ)
    (he.trans_lt hv) hp (show 0 ≤ K * ε ^ 2 * Real.log s ^ M by positivity)
    (fun _ ht => hR _ (ht.trans_eq he)) hX
  refine hmass.trans ((mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hZ D.traceDecay_nonneg)) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add_one hl.ne']
  unfold correctionCost reconstructionCost
  ring

/-- Direct physical-energy formulation. It suffices for the original profiles
to obey the same matched estimate at all transfers to the left of the vertex
and at the one additional point s+i0. The exponent 1−p may differ from the
global Hölder exponent μ of the reconstruction. -/
theorem Rows.correction_mass_of_profile (h : Rows R E μ C) (D : Scalar.Window) (Z : D.Data)
    {s τ p K L ε : ℝ} (hs : 16 ≤ s) (hτ : 0 < τ) (hv : τ < 4)
    (hp : 0 < p) (hp' : p < 1) (hK : 0 ≤ K)
    (hcap : ∀ z : ℂ, z.re ≤ τ ∨ z = (s : ℂ) →
      ∃ f : ℝ → ℂ, E (chartSign true z) z = compress f ∧ TransferEstimate f p (K * ε ^ 2) z)
    (hZ : ‖Z‖ ≤ L * ε ^ 2) :
    contourMass (reconstructedBanks E + D.trace Z) s (ellipseScale s τ) ≤
      correctionCost D (1 - p) p (16 * K) L * ε ^ 2 * Real.log s * s ^ p := by
  have hs₀ : 0 < s := by linarith
  have hs₄ : 4 < s := by linarith
  have hl := Real.log_pos (by linarith : 1 < s)
  have hT : 0 ≤ K * ε ^ 2 := by positivity
  have he := ellipseVertex_ellipseScale hs₄ hτ.le
  have hR (t : ℂ) (ht : t.re ≤ ellipseVertex s (ellipseScale s τ)) :
      LocalizedRow (R t) p (16 * (K * ε ^ 2)) t := by
    obtain ⟨f, hE, hf⟩ := hcap t (Or.inl (ht.trans_eq he))
    have hcut : ¬ OnCut t := fun h₁ => ((ht.trans_eq he).trans_lt hv).not_ge h₁.2
    rw [← h.agree _ _ (onSide_chartSign true t) hcut, hE]
    exact hf.localized hp hp' hT
  have hX : Density (E true s) (1 - p) (16 * (K * ε ^ 2) / s ^ 3) := by
    obtain ⟨f, hE, hf⟩ := hcap s (Or.inr rfl)
    rw [chartSign_of_onSide (Cauchy.real_side true s)] at hE
    rw [hE]
    exact hf.crossed hp hp' hT hs₀
  have hmass := h.correction_mass D Z hs (one_lt_ellipseScale hs₄ hτ)
    (he.trans_lt hv) hp.le (by positivity) hR hX
  refine hmass.trans ((mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hZ D.traceDecay_nonneg)) (by positivity)).trans_eq ?_)
  unfold correctionCost reconstructionCost
  ring

end Reconstruction

end Froissart

/-!
## Compact energy

The global Hölder norm of the twice-subtracted family suffices on compact
energy intervals. No once-subtracted comparison or transfer localization is
needed, so the vertex can pass the point where the energy exponent is one.
-/

namespace Froissart.Reconstruction

open Set Cauchy
open scoped Real
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {R : ℂ → ℝ → ℂ} {E : Bool → ℂ → ℝ → ℂ} {μ C : ℝ}

private theorem sixBanks_bound {G : Bool → Bool → Point → ℂ} {b : Bank} {p : Point}
    {K : ℝ} (h : ∀ j k, ‖pairBank G (b j) (b k) (pairCoordinates j k p)‖ ≤ K) :
    ‖sixBanks G b p‖ ≤ 6 * K := by
  have h₂ := (norm_add_le _ _).trans (add_le_add (h .s .t) (h .s .u))
  have h₃ := (norm_add_le _ _).trans (add_le_add h₂ (h .t .s))
  have h₄ := (norm_add_le _ _).trans (add_le_add h₃ (h .t .u))
  have h₅ := (norm_add_le _ _).trans (add_le_add h₄ (h .u .s))
  exact ((norm_add_le _ _).trans (add_le_add h₅ (h .u .t))).trans_eq (by ring)

/-- All six chart terms on any bounded subset of the full bank. -/
theorem Rows.norm_reconstructedBanks_le (h : Rows R E μ C) {S : ℝ} (hS : 1 ≤ S)
    (b : Bank) (p : Point) (hp : ∀ j, ‖coordinate j p‖ ≤ S) :
    ‖reconstructedBanks E b p‖ ≤ 6 * (factor μ * C * S ^ 2) := by
  have hπ : ‖π⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  rw [reconstructedBanks, Pi.smul_apply, Pi.smul_apply, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hπ).trans (sixBanks_bound fun j k => ?_)
  have hj := onSide_chartSign (b j) (coordinate j p)
  have hk := onSide_chartSign (b k) (coordinate k p)
  have hpow : ‖coordinate j p‖ ^ (2 - μ) ≤ S ^ (2 : ℕ) := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow (norm_nonneg _) (hp j) (by linarith [h.lt_one] : 0 ≤ 2 - μ)).trans
      (Real.rpow_le_rpow_of_exponent_le hS (by linarith [h.pos]))
  exact ((h.chart _ _ hk).norm_twiceBank_le hj).trans
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg (factor_nonneg _) h.nonneg))

/-- The two source norms enter the compact estimate linearly. -/
def compactMaximum (D : Scalar.Window) (μ K L S : ℝ) : ℝ :=
  6 * (factor μ * K * S ^ 2) + 3 * D.channelBound * L

theorem compactMaximum_nonneg (D : Scalar.Window) (μ S : ℝ) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) : 0 ≤ compactMaximum D μ K L S := by
  have hμ := factor_nonneg μ
  have hD := D.channelBound_nonneg
  unfold compactMaximum
  positivity

theorem Rows.correction_maximum (h : Rows R E μ C) (D : Scalar.Window) (Z : D.Data)
    {S K L ε : ℝ} (hS : 1 ≤ S) (hC : C ≤ K * ε ^ 2) (hZ : ‖Z‖ ≤ L * ε ^ 2)
    (b : Bank) (p : Point) (hp : ∀ j, ‖coordinate j p‖ ≤ S) :
    ‖(reconstructedBanks E + D.trace Z) b p‖ ≤ compactMaximum D μ K L S * ε ^ 2 := by
  have hD := D.channelBound_nonneg
  have hμ := factor_nonneg μ
  have h₁ := (h.norm_reconstructedBanks_le hS b p hp).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC hμ) (sq_nonneg S)) (by norm_num))
  have h₂ := (D.trace_norm Z b p).trans (mul_le_mul_of_nonneg_left hZ (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold compactMaximum; ring))

/-- Uniform over all spins, all 4 < s ≤ S, and all couplings obeying the
two source estimates. This permits a different fixed vertex in each band. -/
theorem Rows.correction_compact (h : Rows R E μ C) (D : Scalar.Window) (Z : D.Data)
    {s S τ K L ε : ℝ} (hs : 4 < s) (hS : s ≤ S) (hτ : 0 < τ) (hcut : τ < 4)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : C ≤ K * ε ^ 2) (hZ : ‖Z‖ ≤ L * ε ^ 2) (n : ℕ) :
    ‖partialWave (reconstructedBanks E + D.trace Z) n s‖ ≤
      (6 * compactMaximum D μ K L S * S / τ) * ε ^ 2 *
        Real.exp (-(n : ℝ) * Real.arcosh (1 + 2 * τ / (s - 4))) := by
  have hsum := h.reconstruct.add
    ((D.analyticBlock Z).mono (show 0 ≤ 2 - μ by linarith [h.lt_one]))
  refine partialWave_le_ellipseCompact hsum.boundary hsum.holomorphic hs hS hτ hcut
    (compactMaximum_nonneg D μ S hK hL) (fun θ _ => ?_) n
  have hv := (ellipseVertex_ellipseScale hs hτ.le).trans_lt hcut
  have hn := ellipseTransfer_bounds hs.le (zero_lt_one.trans (one_lt_ellipseScale hs hτ)) hv.le θ
  refine h.correction_maximum D Z (by linarith) hC hZ (fun _ => true)
    (s, ellipseTransfer s (ellipseScale s τ) θ) (fun j => ?_)
  cases j with
  | s =>
    rw [coordinate, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ s by linarith)]
    exact hS
  | t => exact hn.1.trans hS
  | u => exact hn.2.1.trans hS

end Froissart.Reconstruction
