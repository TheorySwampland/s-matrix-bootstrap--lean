module

public import Froissart.RateFeedbackMode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High feedback in the physical norm

The real energy is the first argument of the input profile. The direct
and reflected contributions have the same matched integer degree and
the same interpolation parameter. The linear estimate holds even below
the energy switch, where this particular part of the feedback is zero.
-/

@[expose] public section

noncomputable section

open Real Set Froissart.Cauchy

namespace Froissart.Rate

def blend (F : ℕ → ℂ) (n : ℕ) (θ : ℝ) : ℂ :=
  ((1 - θ : ℝ) : ℂ) * F n + (θ:ℂ) * F (n+1)

def highValue (f : ℝ → ℝ → ℝ) (y t : ℝ) : ℂ :=
  blend (fun n => singleFeedback f y n t) (degree y) (fraction y)

def feedbackCost : ℝ := singleSpace + singleEnergy + 8 * responseSize

variable {F G : ℕ → ℂ} {n : ℕ} {θ a b y v t u B M : ℝ} {f : ℝ → ℝ → ℝ}

theorem feedbackCost_nonneg : 0 ≤ feedbackCost :=
  add_nonneg (add_nonneg singleSpace_nonneg singleEnergy_nonneg)
    (mul_nonneg (by norm_num) responseSize_pos.le)

theorem blend_bound (hθ : θ ∈ Icc (0:ℝ) 1) (h₀ : ‖F n‖ ≤ B) (h₁ : ‖F (n+1)‖ ≤ B) :
    ‖blend F n θ‖ ≤ B := by
  unfold blend
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul (θ:ℂ), Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hθ.2), Real.norm_of_nonneg hθ.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left h₁ hθ.1)).trans_eq (by ring)

theorem blend_dist (hθ : θ ∈ Icc (0:ℝ) 1) (h₀ : dist (F n) (G n) ≤ B)
    (h₁ : dist (F (n+1)) (G (n+1)) ≤ B) :
    dist (blend F n θ) (blend G n θ) ≤ B := by
  rw [dist_eq_norm] at h₀ h₁ ⊢
  rw [show blend F n θ - blend G n θ = blend (fun k => F k - G k) n θ by
    unfold blend; ring]
  exact blend_bound hθ h₀ h₁

theorem blend_cell (hab : a ≤ b) (h₀ : ‖F n‖ ≤ B) (h₁ : ‖F (n+1)‖ ≤ B) :
    dist (blend F n b) (blend F n a) ≤ 2 * B * (b-a) := by
  have he : blend F n b - blend F n a = ((b-a : ℝ):ℂ) * (F (n+1) - F n) := by
    unfold blend
    push_cast
    ring
  rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₀))
    (sub_nonneg.mpr hab)).trans_eq (by ring)

theorem blend_drift (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (h : ∀ k : ℕ, degree y ≤ k → k ≤ degree v + 1 → ‖F k‖ ≤ B) :
    dist (blend F (degree v) (fraction v)) (blend F (degree y) (fraction y)) ≤
      2 * B * (κ * log (v/y)) := by
  have hy₁ : 1 ≤ y := by linarith
  have hy₀ := zero_lt_one.trans_le hy₁
  have hθ := fraction_mem hy₁
  have hη := fraction_mem (hy₁.trans hv)
  have hdeg := degree_mono hy₀ hv
  have hstep := degree_step hy₁ hv hv'
  have he : (degree v:ℝ) + fraction v - ((degree y:ℝ) + fraction y) = κ * log (v/y) := by
    rw [degree_fraction, degree_fraction, Real.log_div (hy₀.trans_le hv).ne' hy₀.ne']
    ring
  have hcell (k : ℕ) (hk : degree y ≤ k) (hk' : k ≤ degree v) (a b : ℝ) (hab : a ≤ b) :
      dist (blend F k b) (blend F k a) ≤ 2 * B * (b-a) :=
    blend_cell hab (h k hk (hk'.trans (Nat.le_succ _)))
      (h (k+1) (hk.trans k.le_succ) (Nat.succ_le_succ hk'))
  rcases eq_or_lt_of_le hdeg with heq|hlt
  · have hp := mul_nonneg (by norm_num [κ] : 0 ≤ κ) (log_ratio_mem hy₀ hv hv').1
    rw [heq] at he ⊢
    exact (hcell _ hdeg le_rfl (fraction y) (fraction v) (by linarith)).trans_eq
      (by rw [← he]; ring)
  have heq := Nat.le_antisymm hstep (Nat.succ_le_of_lt hlt)
  have hk : blend F (degree v) 0 = blend F (degree y) 1 := by rw [heq]; simp [blend]
  have h₀ := hcell (degree v) hdeg le_rfl 0 _ hη.1
  have h₁ := hcell (degree y) le_rfl hdeg _ 1 hθ.2
  rw [← hk] at h₁
  apply (dist_triangle _ (blend F (degree v) 0) _).trans
  apply (add_le_add h₀ h₁).trans
  rw [← he, heq]
  push_cast
  exact le_of_eq (by ring)

theorem Spatial.scaled_pair (h : Spatial f M) (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    (physicalWeight y t : ℂ) * highValue f y t =
      filteredChart (weighted f) y true t + filteredChart (weighted f) y true (reflected y t) := by
  have hy' : 1 ≤ y := by linarith
  have h₀ := h.single_identity hy ht
    (offset_mem hy' (n := degree y) le_rfl (Nat.le_succ _))
  have h₁ := h.single_identity hy ht
    (offset_mem hy' (n := degree y + 1) (Nat.le_succ _) le_rfl)
  unfold filteredChart
  rw [highValue, blend, mul_add, mul_left_comm (physicalWeight y t : ℂ) ((1-fraction y : ℝ):ℂ),
    mul_left_comm (physicalWeight y t : ℂ) (fraction y : ℂ), h₀, h₁,
    chartRow_affine _ (degree y) (fraction y) true (t:ℂ),
    chartRow_affine _ (degree y) (fraction y) true (reflected y t : ℂ)]
  ring

theorem Spatial.high_eq (h : Spatial f M) (hy : 20 < y) (ht : t ∈ Icc (4:ℝ) 18) :
    Froissart.transferJump (filteredBanks (weighted f)) t y =
      (physicalWeight y t : ℂ) * highValue f y t := by
  have hy' : 4 ≤ y := by linarith
  have hc := h.regularRows.continuousOn (by linarith : 0 < y)
  have hu := reflected_nonpos hy' ht.1
  have ho : ¬ ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.OnCut
      (reflected y t:ℂ) := by
    simp [ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.OnCut]
    linarith
  rw [h.feedback hy ht.1, h.scaled_pair hy' ht]
  exact congrArg (filteredChart (weighted f) y true t + ·)
    ((chartRow_agree (integrable_light hc) ho (degree y) (fraction y) true).trans
      (regularRow_physical hc hu _ _)).symm

theorem Spatial.high_zero (h : Spatial f M) (hy : 4 ≤ y)
    (ht : t ∈ Icc (4:ℝ) 18) (hz : ∀ x ∈ Icc (4:ℝ) 18, weighted f y x = 0) :
    highValue f y t = 0 := by
  obtain ⟨_,_,hr⟩ := h.regularRows y (by linarith)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (physicalWeight_pos hy t).ne')
  rw [h.scaled_pair hy ht, filteredChart_zero hr hz, filteredChart_zero hr hz, zero_add, mul_zero]

theorem Spatial.high_size (h : Spatial f M) (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    ‖highValue f y t‖ ≤ 2 * responseSize * M := by
  have hy' : 1 ≤ y := by linarith
  exact blend_bound (fraction_mem hy')
    (h.single_size hy (offset_mem hy' le_rfl (Nat.le_succ _)) ht)
    (h.single_size hy (offset_mem hy' (Nat.le_succ _) le_rfl) ht)

theorem Spatial.feedback_size (h : Spatial f M) (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    ‖highValue f y t‖ ≤ feedbackCost * M := by
  apply (h.high_size hy ht).trans
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  unfold feedbackCost
  linarith [singleSpace_nonneg,singleEnergy_nonneg,responseSize_pos]

theorem Spatial.feedback_space (h : Spatial f M) (hy : 4 ≤ y)
    (ht : t ∈ Icc (4:ℝ) 18) (hu : u ∈ Icc (4:ℝ) 18) :
    dist (highValue f y t) (highValue f y u) ≤ feedbackCost * M * |t-u| ^ eighth := by
  have hy' : 1 ≤ y := by linarith
  have hp : singleSpace ≤ feedbackCost := by
    unfold feedbackCost
    linarith [singleEnergy_nonneg,responseSize_pos]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp h.nonneg) (by positivity))
  exact blend_dist (fraction_mem hy')
    (h.single_space hy (offset_mem hy' le_rfl (Nat.le_succ _)) ht hu)
    (h.single_space hy (offset_mem hy' (Nat.le_succ _) le_rfl) ht hu)

theorem Spatial.feedback_energy (h : Spatial f M) (he : LightQuarter f M)
    (hy : 4 ≤ y) (hv : y ≤ v) (ht : t ∈ Icc (4:ℝ) 18) :
    dist (highValue f v t) (highValue f y t) ≤ feedbackCost * M * log (v/y) ^ eighth := by
  have hM := h.nonneg
  have hs := responseSize_pos
  have hy₀ : 0 < y := by linarith
  have hy₁ : 1 ≤ y := by linarith
  have hc := feedbackCost_nonneg
  have hi : 8 * responseSize ≤ feedbackCost := by
    unfold feedbackCost
    linarith [singleSpace_nonneg,singleEnergy_nonneg]
  rcases le_total v (2*y) with hv' | hv'
  · let F := fun k => singleFeedback f y k t
    let G := fun k => singleFeedback f v k t
    have hd := degree_mono hy₀ hv
    have hb (k : ℕ) (hk : degree y ≤ k) (hk' : k ≤ degree v + 1) :
        ‖F k‖ ≤ 2 * responseSize * M :=
      h.single_size hy (offset_pair hy hv hv' hk hk').1 ht
    have hshift := blend_drift (F := F) hy hv hv' hb
    have hη := fraction_mem (hy₁.trans hv)
    have hchange := blend_dist (F := G) (G := F) (n := degree v) hη
      (h.single_energy he hy hv hv' hd (Nat.le_succ _) ht)
      (h.single_energy he hy hv hv' (hd.trans (Nat.le_succ _)) le_rfl ht)
    apply (dist_triangle _ (blend F (degree v) (fraction v)) _).trans
    apply (add_le_add hchange hshift).trans
    have hl := log_ratio_mem hy₀ hv hv'
    have hln := hl.1
    have hk := (mul_le_of_le_one_left hl.1 (by norm_num [κ] : κ ≤ 1)).trans
      (Real.self_le_rpow_of_le_one hl.1 hl.2 (by norm_num [eighth] : eighth ≤ 1))
    have hδ : singleEnergy + 4 * responseSize ≤ feedbackCost := by
      unfold feedbackCost
      linarith [singleSpace_nonneg]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ hM) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hk
      (by positivity : 0 ≤ 2 * (2 * responseSize * M))]
  · have hl : 1/2 ≤ log (v/y) := by
      apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2) ((le_div_iff₀ hy₀).mpr hv'))
      exact le_trans (le_of_eq (by norm_num)) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2))
    have hδ : 1/2 ≤ log (v/y) ^ eighth := by
      apply le_trans _ (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) hl
        (by norm_num [eighth] : 0 ≤ eighth))
      exact Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num [eighth])
    apply (dist_le_norm_add_norm _ _).trans
    apply (add_le_add (h.high_size (hy.trans hv) ht) (h.high_size hy ht)).trans
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul (mul_le_mul_of_nonneg_right hi hM) hδ (by norm_num) (by positivity))

end Froissart.Rate
