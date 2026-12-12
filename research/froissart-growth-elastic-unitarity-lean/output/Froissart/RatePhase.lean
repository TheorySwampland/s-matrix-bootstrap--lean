module

public import Froissart.RateReserve
public import Froissart.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The upper-bank sector and the actual transfer jump

The parameters of the extension depend on the fixed ball and the desired
sector. No energy-dependent operator norm enters the extension. The direct
row is controlled for signed auxiliary data. The reflected row is real and
nonnegative on the prescribed positive cone.
-/

@[expose] public section

noncomputable section

open Real Set Froissart.Cauchy Froissart.Reconstruction

namespace Froissart.Rate

variable {q f : ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {M K D t y θ a : ℝ}
    {z w : ℂ} {n : ℕ}

theorem Sector.re_nonneg (h : Sector D z) (hD : 0 ≤ D) : 0 ≤ z.re :=
  (mul_nonneg hD (abs_nonneg _)).trans h

theorem Sector.real (D : ℝ) (ha : 0 ≤ a) : Sector D (a : ℂ) := by
  simpa [Sector] using ha

theorem Sector.add (hz : Sector D z) (hw : Sector D w) (hD : 0 ≤ D) :
    Sector D (z+w) := by
  rw [Sector, Complex.add_re, Complex.add_im]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hD)
  rw [mul_add]
  exact add_le_add hz hw

theorem Sector.scale (hz : Sector D z) (ha : 0 ≤ a) : Sector D ((a:ℂ)*z) := by
  simp only [Sector, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, abs_mul, abs_of_nonneg ha]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz ha

theorem chartRow_affine (σ : ℝ → ℝ) (n : ℕ) (θ : ℝ) (e : Bool) (z : ℂ) :
    chartRow σ n θ e z =
      ((1-θ : ℝ) : ℂ) * chartRow σ n 0 e z + (θ:ℂ) * chartRow σ (n+1) 0 e z := by
  simp only [chartRow, modeMix, Complex.ofReal_sub, Complex.ofReal_zero, Complex.ofReal_one]
  ring

theorem chartRow_im {μ C : ℝ} (hσ : Regular (light σ) μ C) (ht : t ∈ Icc (4:ℝ) 17)
    (n : ℕ) (θ : ℝ) : (chartRow σ n θ true t).im = σ t := by
  have hc : ContinuousOn σ (Icc 4 18) := by
    apply ContinuousOn.congr (Complex.continuous_re.comp hσ.continuous).continuousOn
    intro x hx
    simp [light, hx]
  have ht' : t ∈ Icc (4:ℝ) 18 := ⟨ht.1, by linarith [ht.2]⟩
  have hπ := Real.pi_ne_zero
  have he := hσ.bank_im (light_real σ) t
  rw [light, indicator_of_mem ht', Complex.ofReal_re] at he
  change (bank (light σ) true t).im = π * σ t at he
  rw [chartRow, conformal_real true (show t < c-d by unfold c d; linarith [ht.2]), modeMix,
    seriesValue_integral hc n t, seriesValue_integral hc (n+1) t]
  simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, he]
  field_simp

theorem Auxiliary.sector_degree (h : Auxiliary q M) (hK : MaskBound K) (hD : 0 ≤ D)
    (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 17) (hn : degree y ≤ n) (hn' : n ≤ degree y + 1) :
    Sector D (chartRow (weighted (extended q M (bufferSize K D)) y) n 0 true t) := by
  have hδ := offset_mem (by linarith : 1 ≤ y) hn hn'
  have hΛ := bufferSize_nonneg hK hD
  obtain ⟨_,_,hσ⟩ := (h.spatial hK hΛ).regularRows y (by linarith)
  have hg := h.phaseData_slice hK hy hΛ hδ
  have hp : 0 ≤ principal y * r t ^ n / π :=
    div_nonneg (mul_nonneg (principal_nonneg hy) (pow_nonneg (r_pos t).le _)) pi_pos.le
  rw [chartRow_phase hσ hg (ht.2.trans (by norm_num : (17:ℝ) ≤ 18)) (fun x _ => phase_match q M (bufferSize K D) hy n x)]
  exact (h.response_sector hK hD hy hδ ht n).scale hp

theorem Auxiliary.sector (h : Auxiliary q M) (hK : MaskBound K) (hD : 0 ≤ D)
    (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 17) :
    Sector D (filteredChart (weighted (extended q M (bufferSize K D))) y true t) := by
  have hθ := fraction_mem (by linarith : 1 ≤ y)
  have h₀ := h.sector_degree hK hD hy ht (n := degree y) le_rfl (Nat.le_succ _)
  have h₁ := h.sector_degree hK hD hy ht (n := degree y + 1) (Nat.le_succ _) le_rfl
  rw [filteredChart, chartRow_affine]
  exact (h₀.scale (sub_nonneg.mpr hθ.2)).add (h₁.scale hθ.1) hD

theorem tail_point_nonneg (ht : t ≤ 0) {x : ℝ} (hx : x ∈ Icc (4:ℝ) 18) (n : ℕ) :
    0 ≤ tail n x t := by
  have hx' := light_support hx
  have htx := ht.trans_lt hx'.1
  rw [tail_factor n htx hx'.2]
  exact mul_nonneg (pow_nonneg (div_pos (r_pos _) (r_pos _)).le _)
    (add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr htx.le))
      (mul_nonneg (mul_nonneg (tailCoeff_nonneg _ _) (r_pos _).le)
        (inv_nonneg.mpr (phase_denominator_pos hx (by linarith : t ≤ 18)).le)))

theorem row_point_nonneg (hσ : ∀ x ∈ Icc (4:ℝ) 18, 0 ≤ σ x) (hθ : θ ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 0) (n : ℕ) : 0 ≤ row σ n θ t := by
  refine mul_nonneg (by positivity : 0 ≤ 1 / π)
    (intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_)
  exact mul_nonneg (hσ _ hx) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hθ.2) (tail_point_nonneg ht hx n))
    (mul_nonneg hθ.1 (tail_point_nonneg ht hx (n+1))))

/-- The argument in the reflected term lies strictly to the left of every cut. -/
theorem Spatial.feedback (h : Spatial f M) (hy : 20 < y) (ht : 4 ≤ t) :
    Froissart.transferJump (filteredBanks (weighted f)) t y =
      filteredChart (weighted f) y true t +
        (row (weighted f y) (degree y) (fraction y) (4-t-y) : ℂ) := by
  have hy' : 0 < y := by linarith
  have hgap (s : ℝ) (hs : 0 < s) :
      filteredChart (weighted f) s true y = filteredChart (weighted f) s false y := by
    obtain ⟨_,_,hr⟩ := h.regularRows s hs
    exact chartRow_gap hr hy _ _
  have hc := h.regularRows.continuousOn hy'
  have hu : 4 - t - y ≤ 0 := by linarith
  have hu' : ¬ ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.OnCut
      ((4 - t - y : ℝ) : ℂ) := by
    simp [ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.OnCut]
    linarith
  have hrefl : filteredChart (weighted f) y false ((4-t-y:ℝ) : ℂ) =
      (row (weighted f y) (degree y) (fraction y) (4-t-y) : ℂ) :=
    (chartRow_agree (integrable_light hc) hu' _ _ _).trans (regularRow_physical hc hu _ _)
  rw [Froissart.transferJump, filteredBanks, h.family.high_feedback hy' hgap,
    hrefl, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

theorem Auxiliary.feedback_sector (h : Auxiliary q M) (hK : MaskBound K) (hD : 0 ≤ D)
    (hq : CorePositive q) (hy : 20 < y) (ht : t ∈ Icc (4:ℝ) 17) :
    Sector D (Froissart.transferJump
      (filteredBanks (weighted (extended q M (bufferSize K D)))) t y) := by
  have hΛ := bufferSize_nonneg hK hD
  have hy' : 4 ≤ y := by linarith
  rw [(h.spatial hK hΛ).feedback hy ht.1]
  exact (h.sector hK hD hy' ht).add (Sector.real D
    (row_point_nonneg (fun _ hx => h.weighted_positive hq hΛ hy' hx)
      (fraction_mem (by linarith : 1 ≤ y)) (by linarith [ht.1]) _)) hD

theorem Auxiliary.feedback_im (h : Auxiliary q M) (hK : MaskBound K) (hD : 0 ≤ D)
    (hy : 20 < y) (ht : t ∈ Icc (4:ℝ) 17) :
    (Froissart.transferJump
      (filteredBanks (weighted (extended q M (bufferSize K D)))) t y).im = weighted q y t := by
  have hs := h.spatial hK (bufferSize_nonneg hK hD)
  obtain ⟨_,_,hr⟩ := hs.regularRows y (by linarith)
  rw [hs.feedback hy ht.1, Complex.add_im, Complex.ofReal_im, add_zero, filteredChart,
    chartRow_im hr ht, h.weighted_agree (by linarith) ht]

/-- Both signs concern the same trace and the physical transfer jump. -/
theorem Auxiliary.feedback_quadrant (h : Auxiliary q M) (hK : MaskBound K) (hD : 0 ≤ D)
    (hq : CorePositive q) (hy : 20 < y) (ht : t ∈ Icc (4:ℝ) 17) :
    let Z := Froissart.transferJump
      (filteredBanks (weighted (extended q M (bufferSize K D)))) t y
    0 ≤ Z.re ∧ 0 ≤ Z.im := by
  refine ⟨(h.feedback_sector hK hD hq hy ht).re_nonneg hD, ?_⟩
  rw [h.feedback_im hK hD hy ht, weighted_eq _ (by linarith : 4 ≤ y)]
  have hy' : 0 < y := by linarith
  exact mul_nonneg (by positivity) (hq y (by linarith) t ht)

end Froissart.Rate
