module

public import Froissart.RateFeedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matched high feedback between two inputs on the same ball

No buffer or majorant coefficient occurs in the difference norm. The
identity on each upper-bank response follows from real linearity, with
the same transfer point, degree and interpolation at both inputs.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Rate

variable {f g q q' : ℝ → ℝ → ℝ} {K M N Λ y v t : ℝ} {n : ℕ}

theorem Auxiliary.diff_slice (h : Auxiliary q M) (h' : Auxiliary q' M)
    (hd : Auxiliary (fun y x => q y x - q' y x) N) (hK : MaskBound K)
    (hy : 4 ≤ y) (Λ : ℝ) :
    Slice (fun x => extended q M Λ y x - extended q' M Λ y x) ((1+K)*N) := by
  have hN := hd.nonneg
  have hk := zero_le_one.trans hK.one
  let G := fun x => q y (corePoint x) - q' y (corePoint x)
  have hs (x : ℝ) : |G x| ≤ N := hd.size _ hy _ (corePoint_band x)
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [h.difference h' hy, corePoint_eq (by norm_num : (4:ℝ) ∈ Icc 4 17),
      h.zero _ hy, h'.zero _ hy, sub_self, mul_zero]
  · rw [h.difference h' hy, taper_zero (by norm_num : 141/8 ≤ (18:ℝ)), zero_mul]
  · intro x _
    rw [h.difference h' hy, abs_mul, abs_of_nonneg (taper_mem x).1]
    apply ((mul_le_of_le_one_left (abs_nonneg _) (taper_mem x).2).trans (hs x)).trans
    exact le_mul_of_one_le_left hN (le_add_of_nonneg_right hk)
  intro x _ u _
  have hΔ : |G x - G u| ≤ N * |x-u| ^ eighth := by
    apply (hd.holder _ hy _ (corePoint_band x) _ (corePoint_band u)).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (Set.abs_projIcc_sub_projIcc (by norm_num : (4:ℝ) ≤ 17)) (by norm_num [eighth])) hN
  rw [h.difference h' hy x Λ, h.difference h' hy u Λ]
  change |taper x * G x - taper u * G u| ≤ _
  rw [show taper x * G x - taper u * G u =
    taper x * (G x - G u) + (taper x - taper u) * G u by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (taper_mem x).1]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (taper_mem x).2).trans hΔ)
    (mul_le_mul (hK.taper x u) (hs u) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem Auxiliary.diff_energy (h : Auxiliary q M) (h' : Auxiliary q' M)
    (hd : Auxiliary (fun y x => q y x - q' y x) N) (hK : MaskBound K)
    (he : CoreQuarter (fun y x => q y x - q' y x) N) (Λ : ℝ) :
    LightQuarter (fun y x => extended q M Λ y x - extended q' M Λ y x) ((1+K)*N) := by
  intro y hy v hv hv' x _
  have hk := zero_le_one.trans hK.one
  have hl := (log_ratio_mem (by linarith : 0 < y) hv hv').1
  dsimp only
  rw [h.difference h' (hy.trans hv), h.difference h' hy, ← mul_sub, abs_mul,
    abs_of_nonneg (taper_mem x).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (taper_mem x).2).trans
  apply (he y hy v hv hv' _ (corePoint_band x)).trans
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hd.nonneg (le_add_of_nonneg_right hk)) (by positivity)

theorem Auxiliary.diff_spatial (h : Auxiliary q M) (h' : Auxiliary q' M)
    (hd : Auxiliary (fun y x => q y x - q' y x) N) (hK : MaskBound K)
    (he : CoreQuarter (fun y x => q y x - q' y x) N) (Λ : ℝ) :
    Spatial (fun y x => extended q M Λ y x - extended q' M Λ y x) ((1+K)*N) := by
  have hs (y : ℝ) (hy : 4 ≤ y) := h.diff_slice h' hd hK hy Λ
  refine ⟨⟨(hs 4 le_rfl).nonneg, fun _ hy => (hs _ hy).continuous, ?_,
    fun _ hy => (hs _ hy).size, ?_⟩, fun _ hy => (hs _ hy).left,
    fun _ hy => (hs _ hy).right, fun _ hy => (hs _ hy).holder⟩
  · intro x _
    simp only [extended, switch_low (by norm_num : (0:ℝ) < 4) (by norm_num [switchStart]),
      zero_mul, sub_self]
  intro y hy v hv hv' x hx
  have hl := log_ratio_mem (by linarith : 0 < y) hv hv'
  exact (h.diff_energy h' hd hK he Λ y hy v hv hv' x hx).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hl.1 hl.2
      (by norm_num [eighth]) (by norm_num [eighth,quarter])) (hs y hy).nonneg)

theorem Spatial.single_sub (h : Spatial f M) (hg : Spatial g N) (hy : 4 ≤ y)
    (ht : t ∈ Icc (4:ℝ) 18) (hn : offset y n ∈ Icc (4:ℝ) 8) :
    singleFeedback f y n t - singleFeedback g y n t =
      singleFeedback (fun y x => f y x - g y x) y n t := by
  have he : stripped (fun y x => f y x - g y x) y n =
      fun x => stripped f y n x + (-1:ℝ) * stripped g y n x := by
    funext x
    unfold stripped
    ring
  have hr (u : ℝ) (hu : u ≤ 18) :
      response (stripped (fun y x => f y x - g y x) y n) n u =
        response (stripped f y n) n u - response (stripped g y n) n u := by
    rw [he, response_linear (h.strip_slice hy hn) (hg.strip_slice hy hn) (-1) hu n]
    simp [sub_eq_add_neg]
  unfold singleFeedback responsePair
  rw [hr t ht.2, hr _ ((reflected_nonpos hy ht.1).trans (by norm_num))]
  ring

theorem Spatial.feedback_sub (h : Spatial f M) (hg : Spatial g N)
    (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    highValue f y t - highValue g y t = highValue (fun y x => f y x - g y x) y t := by
  have hy' : 1 ≤ y := by linarith
  have h₀ := h.single_sub hg hy ht (offset_mem hy' (n := degree y) le_rfl (Nat.le_succ _))
  have h₁ := h.single_sub hg hy ht (offset_mem hy' (n := degree y + 1) (Nat.le_succ _) le_rfl)
  unfold highValue blend
  dsimp only
  rw [← h₀, ← h₁]
  ring

end Froissart.Rate
