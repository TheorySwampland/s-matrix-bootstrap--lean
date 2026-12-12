module

public import Froissart.RateFeedbackKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized pair at a single truncation degree

The two terms of the physical feedback are kept together. In particular
the reflected term uses the same weight as the direct term at transfer t,
and the power of the ratio of the two roots stays inside the estimate.
-/

@[expose] public section

noncomputable section

open Real Set Froissart.Cauchy

namespace Froissart.Rate

def physicalWeight (y t : ℝ) : ℝ := y ^ p t * damping y

def responsePair (f : ℝ → ℝ → ℝ) (y : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  response (stripped f y n) n t +
    ((reflectionRatio y t ^ n : ℝ) : ℂ) * response (stripped f y n) n (reflected y t)

def singleFeedback (f : ℝ → ℝ → ℝ) (y : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (((phaseWeight (offset y n) t)⁻¹ / π : ℝ) : ℂ) * responsePair f y n t

def responseSize : ℝ := responseCost * (9 * phaseCap)

def responseMod : ℝ := responseSpace * (9 * phaseCap)

def pairSpace : ℝ := 2 * responseMod + ratioSpace * responseSize

def pairEnergy : ℝ := 2 * changeCost + (r 4)⁻¹ * responseMod + ratioEnergy * responseSize

def singleSpace : ℝ := pairSpace + 16 * phaseCap * responseSize

def singleEnergy : ℝ := pairEnergy + 2 * phaseCap * responseSize

variable {f : ℝ → ℝ → ℝ} {y v M t u a b : ℝ} {n : ℕ}

theorem responseSize_pos : 0 < responseSize :=
  mul_pos responseCost_pos (mul_pos (by norm_num) phaseCap_pos)

theorem responseMod_nonneg : 0 ≤ responseMod :=
  mul_nonneg responseSpace_nonneg (mul_nonneg (by norm_num) phaseCap_pos.le)

theorem changeCost_nonneg : 0 ≤ changeCost := by
  have hf := factor_nonneg chartOrder
  have he := extraCost_pos
  have hw := phaseCap_pos
  unfold changeCost
  positivity

theorem pairSpace_nonneg : 0 ≤ pairSpace :=
  add_nonneg (mul_nonneg (by norm_num) responseMod_nonneg)
    (mul_nonneg ratioSpace_pos.le responseSize_pos.le)

theorem pairEnergy_nonneg : 0 ≤ pairEnergy :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) changeCost_nonneg)
    (mul_nonneg (inv_pos.mpr (r_pos 4)).le responseMod_nonneg))
    (mul_nonneg ratioEnergy_pos.le responseSize_pos.le)

theorem singleSpace_nonneg : 0 ≤ singleSpace :=
  add_nonneg pairSpace_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) phaseCap_pos.le) responseSize_pos.le)

theorem singleEnergy_nonneg : 0 ≤ singleEnergy :=
  add_nonneg pairEnergy_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) phaseCap_pos.le) responseSize_pos.le)

theorem physicalWeight_pos (hy : 4 ≤ y) (t : ℝ) : 0 < physicalWeight y t := by
  have hl := Real.log_nonneg ((one_le_div (by norm_num : (0:ℝ) < 4)).mpr hy)
  have hy' : 0 < y := by linarith
  unfold physicalWeight damping
  positivity

theorem inverse_prefactor (ha : 1 ≤ a) : |a⁻¹ / π| ≤ 1 := by
  have ha' := zero_lt_one.trans_le ha
  rw [abs_of_nonneg (by positivity : 0 ≤ a⁻¹ / π)]
  exact (div_le_self (by positivity) (by linarith [Real.one_le_pi_div_two])).trans
    (inv_le_one_of_one_le₀ ha)

theorem inverse_variation (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |a⁻¹ / π - b⁻¹ / π| ≤ |a-b| := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
  apply le_trans (div_le_self (abs_nonneg _) (by linarith [Real.one_le_pi_div_two]))
  rw [inv_sub_inv ha'.ne' hb'.ne', abs_div, abs_of_pos (mul_pos ha' hb'), abs_sub_comm b]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)

theorem transfer_scale_dist (a b : ℝ) (z w : ℂ) :
    dist ((a : ℂ) * z) ((b : ℂ) * w) ≤ |a| * dist z w + |a-b| * ‖w‖ := by
  rw [dist_eq_norm, dist_eq_norm, show (a:ℂ) * z - (b:ℂ) * w =
    (a:ℂ) * (z-w) + ((a-b : ℝ) : ℂ) * w by push_cast; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul ((a-b : ℝ):ℂ), Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

theorem matched_strip (hy : 4 ≤ y) (f : ℝ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    weighted f y x = (y ^ P₀ * damping y) * r x ^ n * stripped f y n x := by
  rw [weighted_eq f hy x, matched_weight (by linarith : 0 < y) n x]
  unfold stripped damping
  ring

theorem Spatial.single_identity (h : Spatial f M) (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18)
    (hn : offset y n ∈ Icc (4:ℝ) 8) :
    (physicalWeight y t : ℂ) * singleFeedback f y n t =
      chartRow (weighted f y) n 0 true t +
      chartRow (weighted f y) n 0 true (reflected y t) := by
  have hr := h.strip_slice hy hn
  obtain ⟨_,_,hσ⟩ := h.regularRows y (by linarith)
  have hu := reflected_nonpos hy ht.1
  have hmatch (x : ℝ) (_ : x ∈ Icc (4:ℝ) 18) := matched_strip hy f n x
  have hp := zero_lt_one.trans_le (phaseWeight_mem hn ht).1
  have he : physicalWeight y t * ((phaseWeight (offset y n) t)⁻¹ / π) =
      (y ^ P₀ * damping y) * r t ^ n / π := by
    rw [physicalWeight, matched_weight (by linarith : 0 < y) n t]
    field_simp
  have hq : (y ^ P₀ * damping y) * r t ^ n / π * reflectionRatio y t ^ n =
      (y ^ P₀ * damping y) * r (reflected y t) ^ n / π := by
    have ht' := r_pos t
    rw [reflectionRatio, div_pow]
    field_simp
  rw [chartRow_phase hσ hr ht.2 hmatch,
    chartRow_phase hσ hr (hu.trans (by norm_num : (0:ℝ) ≤ 18)) hmatch,
    singleFeedback, ← mul_assoc, ← Complex.ofReal_mul, he, responsePair, mul_add,
    ← mul_assoc _ ((reflectionRatio y t ^ n : ℝ) : ℂ), ← Complex.ofReal_mul, hq]
  <;> rfl

theorem Spatial.response_size (h : Spatial f M) (hy : 4 ≤ y)
    (hn : offset y n ∈ Icc (4:ℝ) 8) (ht : t ≤ 18) :
    ‖response (stripped f y n) n t‖ ≤ responseSize * M :=
  ((h.strip_slice hy hn).response_bound ht n).trans_eq (by unfold responseSize; ring)

theorem Spatial.response_motion (h : Spatial f M) (hy : 4 ≤ y)
    (hn : offset y n ∈ Icc (4:ℝ) 8) (ht : t ≤ 18) (hu : u ≤ 18) :
    dist (response (stripped f y n) n t) (response (stripped f y n) n u) ≤
      responseMod * M * |t-u| ^ eighth :=
  ((h.strip_slice hy hn).response_space ht hu n).trans_eq (by unfold responseMod; ring)

theorem Spatial.pair_size (h : Spatial f M) (hy : 4 ≤ y)
    (hn : offset y n ∈ Icc (4:ℝ) 8) (ht : t ∈ Icc (4:ℝ) 18) :
    ‖responsePair f y n t‖ ≤ 2 * responseSize * M := by
  have hu := (reflected_nonpos hy ht.1).trans (by norm_num : (0:ℝ) ≤ 18)
  have hp := reflectionRatio_pow hy ht n
  unfold responsePair
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1]
  exact (add_le_add (h.response_size hy hn ht.2)
    ((mul_le_of_le_one_left (norm_nonneg _) hp.2).trans (h.response_size hy hn hu))).trans_eq
      (by ring)

theorem Spatial.single_size (h : Spatial f M) (hy : 4 ≤ y)
    (hn : offset y n ∈ Icc (4:ℝ) 8) (ht : t ∈ Icc (4:ℝ) 18) :
    ‖singleFeedback f y n t‖ ≤ 2 * responseSize * M := by
  rw [singleFeedback, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inverse_prefactor (phaseWeight_mem hn ht).1)).trans (h.pair_size hy hn ht)

theorem Spatial.pair_space (h : Spatial f M) (hy : 4 ≤ y)
    (hn : offset y n ∈ Icc (4:ℝ) 8) (ht : t ∈ Icc (4:ℝ) 18) (hu : u ∈ Icc (4:ℝ) 18) :
    dist (responsePair f y n t) (responsePair f y n u) ≤ pairSpace * M * |t-u| ^ eighth := by
  have hM := h.nonneg
  have hr := ratioSpace_pos
  have h₁ := (reflected_nonpos hy ht.1).trans (by norm_num : (0:ℝ) ≤ 18)
  have h₂ := (reflected_nonpos hy hu.1).trans (by norm_num : (0:ℝ) ≤ 18)
  have h₃ := h.response_motion hy hn h₁ h₂
  rw [show reflected y t - reflected y u = -(t-u) by unfold reflected; ring, abs_neg] at h₃
  have hp := reflectionRatio_pow hy ht n
  unfold responsePair
  apply (dist_add_add_le _ _ _ _).trans
  apply le_trans (add_le_add (h.response_motion hy hn ht.2 hu.2) (transfer_scale_dist _ _ _ _))
  rw [abs_of_nonneg hp.1]
  apply le_trans (add_le_add le_rfl (add_le_add
    ((mul_le_of_le_one_left dist_nonneg hp.2).trans h₃)
    (mul_le_mul (ratio_space hy ht hu n) (h.response_size hy hn h₂) (norm_nonneg _) (by positivity))))
  exact le_of_eq (by unfold pairSpace; ring)

theorem Spatial.pair_energy (h : Spatial f M) (he : LightQuarter f M)
    (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (hn : degree y ≤ n) (hn' : n ≤ degree v + 1) (ht : t ∈ Icc (4:ℝ) 18) :
    dist (responsePair f v n t) (responsePair f y n t) ≤
      pairEnergy * M * log (v/y) ^ eighth := by
  have hM := h.nonneg
  have hC := changeCost_nonneg
  have hR := responseMod_nonneg
  have hG := ratioEnergy_pos
  have hlog := log_ratio_mem (by linarith : 0 < y) hv hv'
  have hl := hlog.1
  obtain ⟨ha,hb⟩ := offset_pair hy hv hv' hn hn'
  have h₁ := (reflected_nonpos (hy.trans hv) ht.1).trans (by norm_num : (0:ℝ) ≤ 18)
  have h₂ := (reflected_nonpos hy ht.1).trans (by norm_num : (0:ℝ) ≤ 18)
  have hp := reflectionRatio_pow (hy.trans hv) ht n
  have hn₀ : 1 ≤ n := by unfold degree at hn; omega
  have hr := attenuated_displacement hy hv ht hn₀
  have hback := (dist_triangle _ (response (stripped f v n) n (reflected y t)) _).trans
    (add_le_add (h.response_motion (hy.trans hv) hb h₁ h₂) (h.response_energy he hy hv hv' hn hn' h₂))
  have hw : reflectionRatio v t ^ n *
      dist (response (stripped f v n) n (reflected v t))
        (response (stripped f y n) n (reflected y t)) ≤
      ((r 4)⁻¹ * responseMod + changeCost) * M * log (v/y) ^ eighth := by
    apply (mul_le_mul_of_nonneg_left hback hp.1).trans
    rw [mul_add, mul_left_comm (reflectionRatio v t ^ n) (responseMod*M)]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ responseMod*M))
      (mul_le_of_le_one_left (by positivity : 0 ≤ changeCost * M * log (v/y) ^ eighth) hp.2))
    exact le_of_eq (by ring)
  have hratio := (ratio_energy hy hv ht n).trans (mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_le_one hl hlog.2 (by norm_num [eighth] : eighth ≤ 1)) hG.le)
  unfold responsePair
  apply (dist_add_add_le _ _ _ _).trans
  apply le_trans (add_le_add (h.response_energy he hy hv hv' hn hn' ht.2)
    (transfer_scale_dist _ _ _ _))
  rw [abs_of_nonneg hp.1]
  apply le_trans (add_le_add le_rfl (add_le_add hw (mul_le_mul hratio
    (h.response_size hy ha h₂) (norm_nonneg _) (by positivity))))
  exact le_of_eq (by unfold pairEnergy; ring)

theorem Spatial.single_space (h : Spatial f M) (hy : 4 ≤ y)
    (hn : offset y n ∈ Icc (4:ℝ) 8) (ht : t ∈ Icc (4:ℝ) 18) (hu : u ∈ Icc (4:ℝ) 18) :
    dist (singleFeedback f y n t) (singleFeedback f y n u) ≤
      singleSpace * M * |t-u| ^ eighth := by
  have hW := phaseCap_pos
  have hp := phaseWeight_mem hn ht
  have hq := phaseWeight_mem hn hu
  have hdiff := (inverse_variation hp.1 hq.1).trans (phaseWeight_holder hn ht hu)
  unfold singleFeedback
  apply (transfer_scale_dist _ _ _ _).trans
  apply le_trans (add_le_add
    ((mul_le_of_le_one_left dist_nonneg (inverse_prefactor hp.1)).trans (h.pair_space hy hn ht hu))
    (mul_le_mul hdiff (h.pair_size hy hn hu) (norm_nonneg _) (by positivity)))
  exact le_of_eq (by unfold singleSpace; ring)

theorem Spatial.single_energy (h : Spatial f M) (he : LightQuarter f M)
    (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (hn : degree y ≤ n) (hn' : n ≤ degree v + 1) (ht : t ∈ Icc (4:ℝ) 18) :
    dist (singleFeedback f v n t) (singleFeedback f y n t) ≤
      singleEnergy * M * log (v/y) ^ eighth := by
  have hW := phaseCap_pos
  have hlog := log_ratio_mem (by linarith : 0 < y) hv hv'
  have hl := hlog.1
  obtain ⟨ha,hb⟩ := offset_pair hy hv hv' hn hn'
  have hp := phaseWeight_mem hb ht
  have hq := phaseWeight_mem ha ht
  have hdiff := (inverse_variation hp.1 hq.1).trans
    ((phaseWeight_change hy hv hv' hn hn' ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' hl hlog.2 (by norm_num [eighth] : 0 ≤ eighth)
        (by norm_num [eighth,quarter] : eighth ≤ quarter)) hW.le))
  unfold singleFeedback
  apply (transfer_scale_dist _ _ _ _).trans
  apply le_trans (add_le_add ((mul_le_of_le_one_left dist_nonneg (inverse_prefactor hp.1)).trans
    (h.pair_energy he hy hv hv' hn hn' ht))
    (mul_le_mul hdiff (h.pair_size hy ha ht) (norm_nonneg _) (by positivity)))
  exact le_of_eq (by unfold singleEnergy; ring)

end Froissart.Rate
