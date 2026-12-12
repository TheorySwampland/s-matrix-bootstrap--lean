module

public import Froissart.KernelTransport
public import Froissart.KernelParameter
public import Froissart.KernelPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The physical kernel takes values in the closed half-strip space

There is no input hypothesis at the moving boundary. The last factor of q
makes the small output continuous at x=4 uniformly over all log energies.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Kernel

open Profile (X Time Input State)

def response (F G : Input) (x : X) (z : Time) :=
  if 4 < x.val then outer x z * (cost z * damp (Rate.p x) (delay x)) *
    fold (Rate.p x) (ratio x) (remaining x z) (packet F G x)
  else 0

def baseCost (A : ℝ) := 32 * A * allowance A

def totalCost (A : ℝ) := (2+A)*baseCost A + transportCost A

structure Estimate (A C P : ℝ) : Prop where
  par : ParameterBound A
  shape : ShapeBound C
  packet : PacketBound P

variable {A C P δ : ℝ} {x y : X} {z t : Time}

theorem estimate_exists : ∃ A C P, Estimate A C P := by
  obtain ⟨A,hA⟩ := exists_parameterBound
  obtain ⟨C,hC⟩ := exists_shapeBound
  obtain ⟨P,hP⟩ := exists_packetBound
  exact ⟨A,C,P,hA,hC,hP⟩

theorem ratio_four : ratio 4 = 0 := by
  have h := ratio_mul (le_refl (4:ℝ))
  rw [sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem response_four (F G : Input) (hx : x.val = 4) (z : Time) :
    response F G x z = 0 := by simp [response,hx]

namespace Estimate

variable (h : Estimate A C P)
include h

theorem pos : 0 < A := zero_lt_one.trans_le h.par.one

theorem base_pos : 0 < baseCost A := by
  have ha := h.pos
  have hl := allowance_pos ha.le
  unfold baseCost
  positivity

theorem base_le : 2 * baseCost A + A * baseCost A ≤ totalCost A := by
  rw [totalCost,add_mul]
  exact le_add_of_nonneg_right (transportCost_pos h.pos).le

theorem total_pos : 0 < totalCost A := by
  have hb := h.base_pos
  exact lt_of_lt_of_le (by have := h.pos; positivity) h.base_le

def site (F G : Input) (hx : 4 < x.val) (z : Time) : Site A (P * ‖F‖ * ‖G‖) where
  z := z.val
  l := delay x
  p := Rate.p x
  off := offset x z
  a := outer x z
  f := Kernel.packet F G x
  z_nonneg := z.property
  l_nonneg := (delay_pos hx).le
  q_mem := by rw [exp_neg_delay hx]; exact ratio_mem x.property
  power := h.par.power x
  offset := h.par.small x z
  size := h.par.size x z
  packet := h.packet.size F G x

theorem site_q (F G : Input) (hx : 4 < x.val) (z : Time) :
    (h.site F G hx z).q = ratio x := exp_neg_delay hx

theorem result (F G : Input) (hx : 4 < x.val) (z : Time) :
    (h.site F G hx z).result = response F G x z := by
  rw [Site.result,Site.val,h.site_q,response,ite_eq_left hx]
  rfl

theorem decay (F G : Input) (x : X) (z : Time) :
    |response F G x z| ≤ baseCost A * C * (P*‖F‖*‖G‖) * ratio x := by
  rcases x.property.1.eq_or_lt with hx|hx
  · rw [response_four F G hx.symm,← hx,ratio_four,mul_zero,abs_zero]
  have ha := (h.site F G hx z).result_decay h.par.one h.shape
  rw [h.result,h.site_q] at ha
  exact ha.trans_eq (by unfold baseCost; ring)

theorem base (F G : Input) (x : X) (z : Time) :
    |response F G x z| ≤ baseCost A * C * (P*‖F‖*‖G‖) := by
  have hP := h.packet.pos
  have hB := h.base_pos
  have hC := h.shape.pos
  exact (h.decay F G x z).trans (mul_le_of_le_one_right (by positivity) (ratio_lt _).le)

theorem compare_four (F G : Input) (z : Time) (hx : x.val = 4)
    (hd : δ ∈ Icc (0:ℝ) 1) (hxy : dist x y ≤ δ^2) :
    |response F G y z| ≤ totalCost A * C * (P*‖F‖*‖G‖) * δ := by
  have hr := h.par.param x y
  rw [hx,ratio_four,zero_sub,abs_neg] at hr
  have hP := h.packet.pos
  have hB := h.base_pos
  have hC := h.shape.pos
  have hA := h.pos
  have hq : ratio y ≤ A*δ := by
    have hu := mul_le_mul_of_nonneg_left (show dist x y ≤ δ from
      hxy.trans (by nlinarith [hd.1,hd.2])) hA.le
    linarith only [hr,hu,le_abs_self (ratio y),abs_nonneg (Rate.p 4 - Rate.p y)]
  have hw : A*baseCost A ≤ totalCost A := by linarith [h.base_le]
  refine (h.decay F G y z).trans
    ((mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hw
    (show 0 ≤ C*(P*‖F‖*‖G‖)*δ by have := hd.1; positivity)]

theorem near (F G : Input) (hd : δ ∈ Icc (0:ℝ) 1)
    (hzt : dist x y + dist z t ≤ δ^2) (hxy : dist x y ^ (1/8:ℝ) ≤ δ) :
    dist (response F G x z) (response F G y t) ≤
      totalCost A * C * (P*‖F‖*‖G‖) * δ := by
  have dx : dist x y ≤ δ^2 := (le_add_of_nonneg_right dist_nonneg).trans hzt
  have dz : dist z t ≤ δ^2 := (le_add_of_nonneg_left dist_nonneg).trans hzt
  rw [Real.dist_eq]
  rcases x.property.1.eq_or_lt with hx|hx
  · rw [response_four F G hx.symm,zero_sub,abs_neg]
    exact h.compare_four F G t hx.symm hd dx
  rcases y.property.1.eq_or_lt with hy|hy
  · rw [response_four F G hy.symm,sub_zero]
    exact h.compare_four F G z hy.symm hd (by rwa [dist_comm])
  have hu := (h.par.change x y z t).trans (mul_le_mul_of_nonneg_left hzt h.pos.le)
  have hn : Site.Near (h.site F G hx z) (h.site F G hy t) δ := by
    refine ⟨hd,?_,?_,?_,?_,?_⟩
    · exact dz
    · rw [h.site_q,h.site_q]
      exact (h.par.param x y).trans (mul_le_mul_of_nonneg_left dx h.pos.le)
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hu
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hu
    · exact fun u v h₁ h₂ => (h.packet.change F G x y u v h₁ h₂).trans
        (mul_le_mul_of_nonneg_left hxy (h.packet.size F G x).nonneg)
  have ht : transportCost A ≤ totalCost A := le_add_of_nonneg_left
    (by have := h.pos; have := h.base_pos; positivity)
  rw [← h.result F G hx z,← h.result F G hy t]
  refine (hn.bound h.par.one h.shape).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht h.shape.pos.le) (h.packet.size F G x).nonneg) hd.1

theorem far (F G : Input) (x y : X) (z t : Time) (hd : 1 ≤ δ) :
    dist (response F G x z) (response F G y t) ≤
      totalCost A * C * (P*‖F‖*‖G‖) * δ := by
  have hb := h.base_pos
  have ha := h.pos
  have hu : 2*baseCost A ≤ totalCost A :=
    (le_add_of_nonneg_right (mul_nonneg ha.le hb.le)).trans h.base_le
  have hP := h.packet.pos
  have hC := h.shape.pos
  have ht := h.total_pos
  rw [Real.dist_eq]
  refine (abs_sub _ _).trans ((add_le_add (h.base F G x z) (h.base F G y t)).trans ?_)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hd)
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ C*(P*‖F‖*‖G‖) by positivity)]

theorem bounds (F G : Input) : Profile.Bounds Profile.fourth (response F G)
    (totalCost A * C * (P*‖F‖*‖G‖)) := by
  have hP := h.packet.pos
  have hC := h.shape.pos
  have hA := h.pos
  have hB := h.base_pos
  have ht := h.total_pos
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x z
    rw [Real.norm_eq_abs]
    have hw : baseCost A ≤ totalCost A := by
      linarith [h.base_le,mul_nonneg hA.le hB.le]
    exact (h.base F G x z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw hC.le) (by positivity))
  · intro x y z
    rcases le_total (dist x y) 1 with hxy|hxy
    · refine h.near F G ⟨by positivity,rpow_le_one dist_nonneg hxy (by norm_num)⟩ ?_ le_rfl
      rw [dist_self,add_zero,← rpow_mul_natCast dist_nonneg]
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' dist_nonneg hxy
        (by norm_num : (0:ℝ) ≤ 1/8 * (2:ℕ)) (by norm_num : (1:ℝ)/8 * (2:ℕ) ≤ 1)
    exact h.far F G _ _ _ _ (one_le_rpow hxy (by norm_num))
  · intro x z t
    change _ ≤ _ * dist z t ^ (1/4:ℝ)
    rcases le_total (dist z t) 1 with hzt|hzt
    · refine h.near F G ⟨by positivity,rpow_le_one dist_nonneg hzt (by norm_num)⟩ ?_ ?_
      · rw [dist_self,zero_add,← rpow_mul_natCast dist_nonneg]
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' dist_nonneg hzt
          (by norm_num : (0:ℝ) ≤ 1/4 * (2:ℕ)) (by norm_num : (1:ℝ)/4 * (2:ℕ) ≤ 1)
      rw [dist_self,zero_rpow (by norm_num : (1:ℝ)/8 ≠ 0)]
      positivity
    exact h.far F G _ _ _ _ (one_le_rpow hzt (by norm_num))

end Estimate

end Froissart.Kernel
