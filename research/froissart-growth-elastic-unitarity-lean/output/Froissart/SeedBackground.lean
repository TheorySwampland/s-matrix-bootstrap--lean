module

public import Froissart.BackgroundWave
public import Froissart.TrialReal
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two scalar data for the positive background

The angular average for the imaginary part is obtained by applying the same
real projection to the trace multiplied by −i. The extra inverse speed is
kept bounded through the elastic threshold. Both scalar identities hold on
the whole closed window, including s = 4 and the absorption onset at 17.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

open Scalar.Window (standard speed speed_of_ge speed_of_le angle_dist)
open BoundedHolder (value ofBounds)

namespace TrialReal

variable {A : Point → ℂ} {B D : Trace} {R S : ℝ}

theorem AngularBound.add (h : AngularBound B R) (g : AngularBound D S) :
    AngularBound (B+D) (R+S) := by
  refine ⟨add_nonneg h.nonneg g.nonneg, ?_, ?_⟩
  · intro s z hz
    change ‖sample B s z + sample D s z‖ ≤ R+S
    exact (norm_add_le _ _).trans (add_le_add (h.size s z hz) (g.size s z hz))
  intro s t z hz
  change dist (sample B s z + sample D s z) (sample B t z + sample D t z) ≤ _
  rw [add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (h.holder s t z hz) (g.holder s t z hz))

theorem AngularBound.mul (h : AngularBound B R) (g : AngularBound D S) :
    AngularBound (B*D) (2*R*S) := by
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) h.nonneg) g.nonneg, ?_, ?_⟩
  · intro s z hz
    change ‖sample B s z * sample D s z‖ ≤ 2*R*S
    rw [norm_mul]
    exact (mul_le_mul (h.size s z hz) (g.size s z hz) (norm_nonneg _) h.nonneg).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h.nonneg (by norm_num)) g.nonneg)
  intro s t z hz
  change dist (sample B s z * sample D s z) (sample B t z * sample D t z) ≤ _
  calc
    _ ≤ dist (sample B s z * sample D s z) (sample B s z * sample D t z) +
        dist (sample B s z * sample D t z) (sample B t z * sample D t z) :=
      dist_triangle _ _ _
    _ = ‖sample B s z‖ * dist (sample D s z) (sample D t z) +
        dist (sample B s z) (sample B t z) * ‖sample D t z‖ := by
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,
        ← mul_sub,← sub_mul,norm_mul,norm_mul]
    _ ≤ R * (S * dist s t ^ standard.μ.val) +
        (R * dist s t ^ standard.μ.val) * S :=
      add_le_add
        (mul_le_mul (h.size s z hz) (g.holder s t z hz) dist_nonneg h.nonneg)
        (mul_le_mul (h.holder s t z hz) (g.size t z hz) (norm_nonneg _)
          (mul_nonneg h.nonneg (Real.rpow_nonneg dist_nonneg _)))
    _ = _ := by ring

/-- Auxiliary complex test to reuse the existing real angular projection. -/
def imagTrace (B : Trace) : Trace := fun b p => -Complex.I * B b p

theorem imagTrace_bank (hb : HasBankValues A B) :
    HasBankValues (fun p => -Complex.I * A p) (imagTrace B) := by
  have h : HasBankValues (fun _ => -Complex.I) (fun _ _ => -Complex.I) :=
    bank_of_compactHolder (by norm_num : (0 : ℝ) < 1/2)
      (fun _ _ _ => tendsto_const_nhds) (fun _ _ => CompactHolder.const _)
  exact bank_mul h hb

theorem AngularBound.rotate (h : AngularBound B R) : AngularBound (imagTrace B) R := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro s z hz
    change ‖-Complex.I * sample B s z‖ ≤ R
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
    exact h.size s z hz
  intro s t z hz
  change dist (-Complex.I * sample B s z) (-Complex.I * sample B t z) ≤ _
  rw [dist_eq_norm,← mul_sub,norm_mul,norm_neg,Complex.norm_I,one_mul,← dist_eq_norm]
  exact h.holder s t z hz

theorem imagTrace_wave (B : Trace) (n : ℕ) (s : ℝ) :
    partialWave (imagTrace B) n s = -Complex.I * partialWave B n s := by
  have he : upperTrace (imagTrace B) s = fun t => -Complex.I * upperTrace B s t := rfl
  simp only [partialWave,he,mul_assoc,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem AngularBound.wave_im (h : AngularBound B R) (hb : HasBankValues A B) (s : WindowBand) :
    (partialWave B 0 s.val).im = speed s.val * value (project (imagTrace B)) s := by
  have he := h.rotate.wave (imagTrace_bank hb) s
  rw [imagTrace_wave] at he
  simpa [Complex.mul_re] using he

/-- The denominator is unchanged at s ≥ 17. Its continuation below 17
prevents the introduction of a spurious pole at s = 4. -/
def safeSpeed (s : WindowBand) := max (speed s.val) (speed 17)

theorem safeSpeed_ge (s : WindowBand) : 1/2 ≤ safeSpeed s := by
  unfold safeSpeed
  refine le_trans ?_ (le_max_right _ _)
  rw [speed_of_ge (by norm_num : (4 : ℝ) ≤ 17)]
  exact Real.le_sqrt_of_sq_le (by norm_num)

theorem safeSpeed_pos (s : WindowBand) : 0 < safeSpeed s :=
  lt_of_lt_of_le (by norm_num) (safeSpeed_ge s)

theorem safeSpeed_eq {s : WindowBand} (hs : 17 ≤ s.val) : safeSpeed s = speed s.val := by
  unfold safeSpeed
  refine max_eq_left ?_
  rw [speed_of_ge (by norm_num : (4 : ℝ) ≤ 17),speed_of_ge s.property.1]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by norm_num) (by linarith : 0 < s.val)]
  linarith

theorem inv_safeSpeed_le (s : WindowBand) : ‖(safeSpeed s)⁻¹‖ ≤ 2 := by
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (safeSpeed_pos s))]
  exact (inv_anti₀ (by norm_num) (safeSpeed_ge s)).trans_eq (by norm_num)

theorem inv_safeSpeed_dist (s t : WindowBand) :
    dist (safeSpeed s)⁻¹ (safeSpeed t)⁻¹ ≤ 4 * dist s t ^ standard.μ.val := by
  have hm : dist (safeSpeed s) (safeSpeed t) ≤ dist s t ^ standard.μ.val := by
    refine le_trans ?_ (standard.speed_holder s.val t.val)
    rw [Real.dist_eq,Real.dist_eq]
    exact abs_max_sub_max_le_abs _ _ _
  have hp : 1/4 ≤ safeSpeed s * safeSpeed t :=
    (show (1 : ℝ)/4 = 1/2 * (1/2) by norm_num).le.trans
      (mul_le_mul (safeSpeed_ge s) (safeSpeed_ge t) (by norm_num) (safeSpeed_pos s).le)
  rw [dist_inv_inv₀ (safeSpeed_pos s).ne' (safeSpeed_pos t).ne',
    Real.norm_of_nonneg (safeSpeed_pos s).le,Real.norm_of_nonneg (safeSpeed_pos t).le]
  exact (div_le_div₀ (Real.rpow_nonneg dist_nonneg _) hm (by norm_num) hp).trans_eq (by ring)

def speedInverse : standard.Data :=
  ofBounds standard.μ (fun s => (safeSpeed s)⁻¹) (C := 2) (K := 4) (by norm_num)
    inv_safeSpeed_le inv_safeSpeed_dist

def reserveData (B : Trace) : standard.Data := speedInverse * project (imagTrace B)

/-- No division by the physical speed at threshold. The only support
assumption is reality of the original zero wave on (4,17]. -/
theorem AngularBound.reserve_wave (h : AngularBound B R) (hb : HasBankValues A B)
    (hr : ∀ x ∈ Ioc (4 : ℝ) 17, (partialWave B 0 x).im = 0) (s : WindowBand) :
    Scalar.phaseSq s.val * value (reserveData B) s = (partialWave B 0 s.val).im := by
  have hsq : Scalar.phaseSq s.val = speed s.val ^ 2 := by
    rw [speed_of_ge s.property.1]
    exact (Real.sq_sqrt (Scalar.phaseSq_bounds s.property.1).1).symm
  change Scalar.phaseSq s.val * ((safeSpeed s)⁻¹ * value (project (imagTrace B)) s) = _
  rw [hsq]
  calc
    _ = speed s.val / safeSpeed s * (partialWave B 0 s.val).im := by
      rw [h.wave_im hb s]
      ring
    _ = _ := by
      rcases le_or_gt 17 s.val with hs|hs
      · have hp := safeSpeed_pos s
        rw [safeSpeed_eq hs] at hp ⊢
        rw [div_self hp.ne',one_mul]
      rcases s.property.1.eq_or_lt with h₄|h₄
      · rw [h.wave_im hb s,speed_of_le h₄.ge,zero_mul,mul_zero]
      rw [hr s.val ⟨h₄,hs.le⟩,mul_zero]

end TrialReal

namespace Background

open TrialReal (WindowBand AngularBound sample)

private def chartComponent (j : Channel) : Trace :=
  fun b p => chart 17 (b j) (coordinate j p)

private def sampleArg (j : Channel) (s : WindowBand) (z : ℝ) : ℝ :=
  match j with
  | .s => s.val
  | .t => Rate.transfer s.val z
  | .u => Rate.transfer s.val (-z)

private theorem chartComponent_sample (j : Channel) (s : WindowBand) (z : ℝ) :
    sample (chartComponent j) s z = chart 17 true (sampleArg j s z) := by
  cases j with
  | s => rfl
  | t => rfl
  | u =>
    have he : (4 : ℂ) - s.val - Rate.transfer s.val z = (Rate.transfer s.val (-z) : ℂ) := by
      unfold Rate.transfer
      push_cast
      ring
    exact congrArg (chart 17 true) he

private theorem sampleArg_dist (j : Channel) (s t : WindowBand) {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) : dist (sampleArg j s z) (sampleArg j t z) ≤ dist s t := by
  cases j with
  | s => exact le_rfl
  | t => exact angle_dist hz s.val t.val
  | u => exact angle_dist (show -z ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith [hz.2],by linarith [hz.1]⟩) s.val t.val

private theorem chart_unit (x : ℝ) : ‖chart 17 true x‖ ≤ 1 := by
  rw [chart,norm_inv]
  exact inv_le_one_of_one_le₀ (denom_ge (by norm_num) true x)

private theorem chart_eighth (x y : ℝ) :
    dist (chart 17 true x) (chart 17 true y) ≤ 2 * dist x y ^ standard.μ.val := by
  rcases le_total (dist x y) 1 with h|h
  · have hh := chart_holder (by norm_num : (4 : ℝ) ≤ 17)
      (Cauchy.real_side true x) (Cauchy.real_side true y)
    have hdist : dist (x : ℂ) (y : ℂ) = dist x y := by
      rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,dist_eq_norm]
    rw [hdist] at hh
    exact (hh.trans (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h
      standard.μ.property.1.le standard.half)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) (by norm_num))
  exact (dist_le_norm_add_norm _ _).trans ((add_le_add (chart_unit x) (chart_unit y)).trans
    (by linarith only [Real.one_le_rpow h standard.μ.property.1.le]))

private theorem component_angular (j : Channel) : AngularBound (chartComponent j) 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro s z _
    rw [chartComponent_sample]
    exact (chart_unit _).trans (by norm_num)
  intro s t z hz
  rw [chartComponent_sample,chartComponent_sample]
  exact (chart_eighth _ _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (sampleArg_dist j s t hz) standard.μ.property.1.le)
    (by norm_num))

theorem product_angular : AngularBound productTrace 24 := by
  have h₁ := component_angular .s
  have h₂ := component_angular .t
  have h₃ := component_angular .u
  have h := ((h₁.mul h₂).add (h₂.mul h₃)).add (h₃.mul h₁)
  norm_num at h
  exact h

def product_b : standard.Data := TrialReal.project productTrace

def product_e : standard.Data := TrialReal.reserveData productTrace

theorem product_b_wave (s : WindowBand) :
    (partialWave productTrace 0 s.val).re =
      Real.sqrt ((s.val - 4) / s.val) * value product_b s := by
  rw [← speed_of_ge s.property.1]
  exact product_angular.wave (product_block (by norm_num : (4 : ℝ) ≤ 17)).boundary s

theorem product_e_wave (s : WindowBand) :
    Scalar.phaseSq s.val * value product_e s = (partialWave productTrace 0 s.val).im :=
  product_angular.reserve_wave (product_block (by norm_num : (4 : ℝ) ≤ 17)).boundary
    (fun x hx => seedInput.real x hx 0 ⟨0,rfl⟩) s

end Background

end Froissart
