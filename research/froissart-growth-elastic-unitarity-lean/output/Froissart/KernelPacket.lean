module

public import Froissart.KernelCoordinate
public import Froissart.KernelIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulling the two physical inputs to threshold-centered rapidities

At fixed rapidity the shift and its scalar multiplier are functions on a
compact box. The only unbounded coordinate remaining in an evaluation is
the common additive translation of log energy. It cancels when comparing
the same rapidity at two values of x.

The extension to nonpositive rapidities is continuous. The formula with
the ray weight is only asserted at positive rapidity.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Kernel

open Profile (X Time Input)

namespace PacketCoordinate

/-- Coordinates x, exp(-max 0 u), 1/(1+max 0 u). -/
def slab : Set (ℝ × ℝ × ℝ) :=
  Icc (4 : ℝ) (35 / 2) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

def position (x : X) (u : ℝ) : ℝ × ℝ × ℝ :=
  (x.val, clip u, (1 + max 0 u)⁻¹)

def translate (a : ℝ × ℝ × ℝ) : ℝ :=
  2 * (log (1 - ratio a.1 * a.2.1) - log (1 - ratio a.1))

def multiplier (a : ℝ × ℝ × ℝ) : ℝ :=
  exp (Rate.p a.1 * translate a) * ((1 + translate a * a.2.2)⁻¹) ^ 2

theorem position_mem (x : X) (u : ℝ) : position x u ∈ slab := by
  have hu : 1 ≤ 1 + max 0 u := le_add_of_nonneg_right (le_max_left _ _)
  exact ⟨x.property,clip_mem u,inv_nonneg.mpr (zero_le_one.trans hu),inv_le_one_of_one_le₀ hu⟩

theorem position_dist (x x' : X) (u : ℝ) :
    dist (position x u) (position x' u) = dist x x' := by
  unfold position
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Subtype.dist_eq]

theorem continuous_position (x : X) : Continuous (position x) := by
  have h : Continuous (fun u : ℝ ↦ 1 + max 0 u) := by fun_prop
  have hi : Continuous (fun u : ℝ ↦ (1 + max 0 u)⁻¹) :=
    h.inv₀ fun u ↦ (add_pos_of_pos_of_nonneg zero_lt_one (le_max_left (0:ℝ) u)).ne'
  have hc : Continuous clip := by unfold clip; fun_prop
  unfold position
  exact continuous_const.prodMk (hc.prodMk hi)

theorem translate_eq (x : X) (u : ℝ) : translate (position x u) = shift x u := rfl

private theorem ratio_mul_le {a : ℝ × ℝ × ℝ} (ha : a ∈ slab) :
    ratio a.1 * a.2.1 ≤ ratio a.1 :=
  mul_le_of_le_one_right (ratio_mem ha.1).1 ha.2.1.2

theorem translate_nonneg {a : ℝ × ℝ × ℝ} (ha : a ∈ slab) : 0 ≤ translate a :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (log_le_log (sub_pos.mpr (ratio_lt _))
    (sub_le_sub_left (ratio_mul_le ha) _)))

theorem translate_smooth : ContDiffOn ℝ 1 translate slab := by
  have hx : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ a.1) slab := by fun_prop
  have hy : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ a.2.1) slab := by fun_prop
  have hs := hx.sqrt (fun a ha ↦ by linarith [ha.1.1])
  have hr : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ ratio a.1) slab := by
    unfold ratio
    refine (hs.sub contDiffOn_const).div (hs.add contDiffOn_const) ?_
    intro a _
    change √a.1 + 2 ≠ 0
    positivity
  have h₁ : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ 1 - ratio a.1 * a.2.1) slab :=
    contDiffOn_const.sub (hr.mul hy)
  have h₂ : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ 1 - ratio a.1) slab :=
    contDiffOn_const.sub hr
  unfold translate
  exact contDiffOn_const.mul
    ((h₁.log (fun a ha ↦ (sub_pos.mpr ((ratio_mul_le ha).trans_lt (ratio_lt a.1))).ne')).sub
      (h₂.log (fun a _ ↦ (sub_pos.mpr (ratio_lt a.1)).ne')))

theorem power_smooth : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ Rate.p a.1) slab := by
  have hc : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ arcosh ((Rate.c - a.1) / Rate.d)) slab := by
    apply Real.contDiffOn_arcosh.comp (s := slab)
      (f := fun a : ℝ × ℝ × ℝ ↦ (Rate.c - a.1) / Rate.d) (by fun_prop)
    intro a ha
    exact (one_lt_div (by norm_num [Rate.d] : 0 < Rate.d)).mpr
      (by unfold Rate.c Rate.d; linarith [ha.1.2])
  simp_rw [Rate.p,Rate.φ_eq]
  exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.sub hc))

theorem multiplier_smooth : ContDiffOn ℝ 1 multiplier slab := by
  have ht : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ a.2.2) slab := by fun_prop
  have hd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ × ℝ ↦ 1 + translate a * a.2.2) slab :=
    contDiffOn_const.add (translate_smooth.mul ht)
  have hp (a : ℝ × ℝ × ℝ) (ha : a ∈ slab) : 1 + translate a * a.2.2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (translate_nonneg ha) ha.2.2.1)).ne'
  unfold multiplier
  exact (power_smooth.mul translate_smooth).exp.mul ((hd.inv hp).pow 2)

/-- A common bound for the two compact functions. The translation needs
its full Lipschitz estimate before applying the input's Hölder modulus. -/
structure Control (C : ℝ) : Prop where
  one : 1 ≤ C
  size : ∀ x u, |multiplier (position x u)| ≤ C
  change : ∀ x x' u, |multiplier (position x u) - multiplier (position x' u)| ≤
    C * dist x x' ^ (1/8 : ℝ)
  motion : ∀ x x' : X, ∀ u : ℝ, |shift x u - shift x' u| ≤ C * dist x x'

theorem exists_control : ∃ C, Control C := by
  have hc : IsCompact slab := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hv : Convex ℝ slab := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨K,hK⟩ := translate_smooth.exists_lipschitzOnWith one_ne_zero hv hc
  obtain ⟨L,hL⟩ := multiplier_smooth.exists_lipschitzOnWith one_ne_zero hv hc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn multiplier_smooth.continuousOn
  let C := 1 + (K : ℝ) + (L : ℝ) + 2 * |M|
  have hk : 0 ≤ (K : ℝ) := K.property
  have hl : 0 ≤ (L : ℝ) := L.property
  have hm := abs_nonneg M
  have hC : 1 ≤ C := by unfold C; linarith
  have hsize (x : X) (u : ℝ) : |multiplier (position x u)| ≤ |M| := by
    rw [← Real.norm_eq_abs]
    exact (hM _ (position_mem x u)).trans (le_abs_self _)
  refine ⟨C,⟨hC,fun x u ↦ (hsize x u).trans (by unfold C; linarith),?_,?_⟩⟩
  · intro x x' u
    rcases le_total (dist x x') 1 with h|h
    · have he := hL.dist_le_mul _ (position_mem x u) _ (position_mem x' u)
      rw [Real.dist_eq,position_dist] at he
      have hd : dist x x' ≤ dist x x' ^ (1/8 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          dist_nonneg h (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1:ℝ)/8 ≤ 1)
      exact he.trans (mul_le_mul (by unfold C; linarith) hd dist_nonneg (zero_le_one.trans hC))
    exact (abs_sub _ _).trans (((add_le_add (hsize x u) (hsize x' u)).trans
      (by unfold C; linarith : |M| + |M| ≤ C)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hC) (Real.one_le_rpow h (by norm_num))))
  · intro x x' u
    have he := hK.dist_le_mul _ (position_mem x u) _ (position_mem x' u)
    rw [Real.dist_eq,position_dist,translate_eq,translate_eq] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) dist_nonneg)

end PacketCoordinate

open PacketCoordinate

/-- The time argument of the input. The value for u ≤ 0 is the endpoint. -/
def pullTime (x : X) (u : ℝ) : Time :=
  ⟨max 0 u + shift x u, add_nonneg (le_max_left _ _) (shift_nonneg x.property.1 u)⟩

/-- The bounded factor multiplying 4^p exp(pu) w(u) on the ray. -/
def pull (F : Input) (x : X) (u : ℝ) : ℂ :=
  (multiplier (position x u) : ℂ) * Profile.read F x (pullTime x u)

theorem continuous_pullTime (x : X) : Continuous (pullTime x) := by
  have hs : Continuous (shift x) :=
    translate_smooth.continuousOn.comp_continuous (continuous_position x) (position_mem x)
  have h : Continuous (fun u : ℝ ↦ max 0 u + shift x u) :=
    (continuous_const.max continuous_id).add hs
  exact h.subtype_mk (fun u ↦ add_nonneg (le_max_left _ _) (shift_nonneg x.property.1 u))

theorem continuous_pull (F : Input) (x : X) : Continuous (pull F x) := by
  have ha : Continuous (fun u ↦ multiplier (position x u)) :=
    multiplier_smooth.continuousOn.comp_continuous (continuous_position x) (position_mem x)
  have hp : Continuous (fun z : Time ↦ Profile.pair Profile.eighth x z) := by
    unfold Profile.pair
    exact continuous_const.prodMk Metric.Snowflaking.continuous_toSnowflaking
  exact (Complex.continuous_ofReal.comp ha).mul
    (F.continuous.comp (hp.comp (continuous_pullTime x)))

theorem pull_of_nonneg (F : Input) (x : X) {u : ℝ} (hu : 0 ≤ u) :
    pull F x u =
      (Complex.ofReal (exp (Rate.p x * shift x u) * ((1+u) / (1+u+shift x u))^2) : ℂ) *
      Profile.read F x (pullTime x u) := by
  have ht : 0 < 1 + u := by linarith
  have he : (1 + shift x u * (1+u)⁻¹)⁻¹ = (1+u) / (1+u+shift x u) := by
    rw [← div_eq_mul_inv, show 1 + shift x u / (1+u) = (1+u+shift x u) / (1+u) by
      rw [add_div, div_self ht.ne'], inv_div]
  change (Complex.ofReal (exp (Rate.p x * shift x u) *
    ((1 + shift x u * (1 + max 0 u)⁻¹)⁻¹)^2) : ℂ) * Profile.read F x (pullTime x u) = _
  rw [max_eq_right hu,he]

theorem pull_add (F G : Input) (x : X) (u : ℝ) :
    pull (F+G) x u = pull F x u + pull G x u := by
  unfold pull
  change (multiplier (position x u) : ℂ) *
    (Profile.read F x (pullTime x u) + Profile.read G x (pullTime x u)) = _
  rw [mul_add]

theorem pull_smul (c : ℝ) (F : Input) (x : X) (u : ℝ) :
    pull (c • F) x u = (c : ℂ) * pull F x u := by
  unfold pull
  change (multiplier (position x u) : ℂ) * (c • Profile.read F x (pullTime x u)) = _
  rw [Complex.real_smul,mul_left_comm]

theorem pullTime_transfer {x : X} {u : ℝ} (hx : 4 < x.val) (hu : 0 ≤ u) :
    Profile.variableTime (transfer x u) = pullTime x u := by
  have ht : 4 ≤ transfer x u := by
    rw [← exp_shift hx hu]
    exact le_mul_of_one_le_right (by norm_num)
      (Real.one_le_exp_iff.mpr (add_nonneg hu (shift_nonneg hx.le u)))
  apply Subtype.ext
  rw [Profile.variableTime_val ht,← exp_shift hx hu,
    mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),Real.log_exp]
  change u + shift x u = max 0 u + shift x u
  rw [max_eq_right hu]

/-- Exact identification of the input on the positive ray. -/
theorem pull_transfer (F : Input) {x : X} {u : ℝ} (hx : 4 < x.val) (hu : 0 < u) :
    (↑(transfer x u ^ Rate.p x * ((1+log (transfer x u/4))⁻¹)^2) : ℂ) *
      Profile.read F x (Profile.variableTime (transfer x u)) =
    (↑((4 : ℝ) ^ Rate.p x * exp (Rate.p x * u) * w u) : ℂ) * pull F x u := by
  have hlog : log (transfer x u / 4) = u + shift x u := by
    rw [← exp_shift hx hu.le, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),Real.log_exp]
  have hp : transfer x u ^ Rate.p x =
      (4 : ℝ) ^ Rate.p x * exp (Rate.p x * u) * exp (Rate.p x * shift x u) := by
    rw [← exp_shift hx hu.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (exp_pos _).le,
      Real.rpow_def_of_pos (exp_pos _), show (log (exp (u + shift x u))) * Rate.p x =
        Rate.p x * u + Rate.p x * shift x u by rw [Real.log_exp]; ring, Real.exp_add,mul_assoc]
  have hs := shift_nonneg hx.le u
  have h₁ : 0 < 1+u := by positivity
  have h₂ : 0 < 1+u+shift x u := by positivity
  rw [pullTime_transfer hx hu.le,pull_of_nonneg F x hu.le,← mul_assoc,← Complex.ofReal_mul]
  refine congrArg (fun a : ℝ ↦ (a : ℂ) * Profile.read F x (pullTime x u)) ?_
  rw [hp,hlog,w_pos hu,← add_assoc]
  field_simp
  <;> ring

private theorem product_diff (a b c d : ℂ) :
    ‖a*b - c*d‖ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by
  rw [show a*b - c*d = (a-c)*b + c*(b-d) by ring,← norm_mul,← norm_mul]
  exact norm_add_le _ _

namespace PacketCoordinate

def pullCost (C : ℝ) : ℝ := C * (1 + C ^ (1/8 : ℝ))

namespace Control

variable {C : ℝ}

theorem pullCost_ge (h : Control C) : C ≤ pullCost C :=
  le_mul_of_one_le_right (zero_le_one.trans h.one)
    (le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans h.one) _))

theorem pullCost_pos (h : Control C) : 0 < pullCost C :=
  zero_lt_one.trans_le (h.one.trans h.pullCost_ge)

theorem time_dist (h : Control C) (x x' : X) (u : ℝ) :
    dist (pullTime x u) (pullTime x' u) ≤ C * dist x x' := by
  rw [Subtype.dist_eq,Real.dist_eq]
  change |max 0 u + shift x u - (max 0 u + shift x' u)| ≤ _
  rw [show max 0 u + shift x u - (max 0 u + shift x' u) = shift x u - shift x' u by ring]
  exact h.motion _ _ _

theorem read_change (h : Control C) (F : Input) (x x' : X) (u : ℝ) :
    ‖Profile.read F x (pullTime x u) - Profile.read F x' (pullTime x' u)‖ ≤
      ‖F‖ * (C ^ (1/8 : ℝ) * dist x x' ^ (1/8 : ℝ)) := by
  have hm := F.dist_apply_le_norm_mul_dist
    (Profile.pair Profile.eighth x (pullTime x u))
    (Profile.pair Profile.eighth x' (pullTime x' u))
  rw [Profile.dist_pair] at hm
  rw [← dist_eq_norm]
  refine hm.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (norm_nonneg F))
  · exact le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _)
      (Real.one_le_rpow h.one (by norm_num))
  · have hd := Real.rpow_le_rpow dist_nonneg (h.time_dist x x' u)
      (by norm_num : (0 : ℝ) ≤ 1/8)
    rw [Real.mul_rpow (zero_le_one.trans h.one) dist_nonneg] at hd
    exact hd

theorem pull_size (h : Control C) (F : Input) (x : X) (u : ℝ) :
    ‖pull F x u‖ ≤ pullCost C * ‖F‖ := by
  rw [pull,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ((h.size _ _).trans h.pullCost_ge) (Profile.point F _ _)
    (norm_nonneg _) h.pullCost_pos.le

theorem pull_change (h : Control C) (F : Input) (x x' : X) (u : ℝ) :
    ‖pull F x u - pull F x' u‖ ≤ pullCost C * ‖F‖ * dist x x' ^ (1/8 : ℝ) := by
  have hc := zero_le_one.trans h.one
  unfold pull
  refine (product_diff _ _ _ _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add
    (mul_le_mul (h.change x x' u) (Profile.point F _ _) (norm_nonneg _)
      (mul_nonneg hc (Real.rpow_nonneg dist_nonneg _)))
    (mul_le_mul (h.size x' u) (h.read_change F x x' u) (norm_nonneg _) hc)).trans_eq
    (by unfold pullCost; ring)

end Control
end PacketCoordinate

/-- Real inner product of the two pulled inputs, with independent rapidities. -/
def packet (F G : Input) (x : X) : Packet :=
  fun q ↦ (pull F x q.1 * star (pull G x q.2)).re

theorem packet_apply (F G : Input) (x : X) (u v : ℝ) :
    packet F G x (u,v) =
      (pull F x u).re * (pull G x v).re + (pull F x u).im * (pull G x v).im := by
  simp only [packet,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add]

theorem packet_diagonal (F : Input) (x : X) : packet F F x = phasePair (pull F x) := by
  funext q
  exact packet_apply F F x q.1 q.2

theorem packet_measurable (F G : Input) (x : X) : Measurable (packet F G x) := by
  have hf : Continuous (fun q : ℝ × ℝ ↦ pull F x q.1) :=
    (continuous_pull F x).comp continuous_fst
  have hg : Continuous (fun q : ℝ × ℝ ↦ pull G x q.2) :=
    (continuous_pull G x).comp continuous_snd
  exact (Complex.continuous_re.comp (hf.mul hg.star)).measurable

theorem packet_add_left (F G H : Input) (x : X) :
    packet (F + G) H x = packet F H x + packet G H x := by
  funext q
  rcases q with ⟨u,v⟩
  simp only [Pi.add_apply,packet_apply,pull_add,Complex.add_re,Complex.add_im]
  ring

theorem packet_add_right (F G H : Input) (x : X) :
    packet F (G + H) x = packet F G x + packet F H x := by
  funext q
  rcases q with ⟨u,v⟩
  simp only [Pi.add_apply,packet_apply,pull_add,Complex.add_re,Complex.add_im]
  ring

theorem packet_smul_left (c : ℝ) (F G : Input) (x : X) :
    packet (c • F) G x = c • packet F G x := by
  funext q
  rcases q with ⟨u,v⟩
  simp only [Pi.smul_apply,smul_eq_mul,packet_apply,pull_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem packet_smul_right (c : ℝ) (F G : Input) (x : X) :
    packet F (c • G) x = c • packet F G x := by
  funext q
  rcases q with ⟨u,v⟩
  simp only [Pi.smul_apply,smul_eq_mul,packet_apply,pull_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The physical diagonal as it occurs before the two Jacobians are inserted. -/
theorem packet_transfer (F : Input) {x : X} {u v : ℝ}
    (hx : 4 < x.val) (hu : 0 < u) (hv : 0 < v) :
    phasePair (fun y ↦ (↑(y ^ Rate.p x * ((1+log (y/4))⁻¹)^2) : ℂ) *
      Profile.read F x (Profile.variableTime y)) (transfer x u,transfer x v) =
    ((4 : ℝ) ^ Rate.p x)^2 * exp (Rate.p x * (u+v)) * (w u * w v) * packet F F x (u,v) := by
  simp only [phasePair,pull_transfer F hx hu,pull_transfer F hx hv,packet_apply,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  rw [mul_add (Rate.p x) u v,Real.exp_add]
  ring

/-- Bounds used to integrate and to compare the full rapidity packets. -/
structure PacketBound (P : ℝ) : Prop where
  pos : 0 < P
  size : ∀ F G : Input, ∀ x : X, Bounded (packet F G x) (P * ‖F‖ * ‖G‖)
  change : ∀ F G : Input, ∀ x x' : X, ∀ u v : ℝ, 0 < u → 0 < v →
    |packet F G x (u,v) - packet F G x' (u,v)| ≤
      P * ‖F‖ * ‖G‖ * dist x x' ^ (1/8 : ℝ)

private theorem re_pair_size (a b : ℂ) : |(a * star b).re| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.star_def,Complex.norm_conj])

private theorem re_pair_change (a b c d : ℂ) :
    |(a * star b).re - (c * star d).re| ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((product_diff _ _ _ _).trans_eq ?_)
  rw [← star_sub]
  simp only [Complex.star_def,Complex.norm_conj]

theorem exists_packetBound : ∃ P, PacketBound P := by
  obtain ⟨C,h⟩ := PacketCoordinate.exists_control
  have hc := h.pullCost_pos
  refine ⟨2 * pullCost C ^ 2,⟨by positivity,?_,?_⟩⟩
  · intro F G x
    refine ⟨packet_measurable F G x,by positivity,?_⟩
    intro u v _ _
    refine (re_pair_size (pull F x u) (pull G x v)).trans ?_
    have hh := mul_le_mul (h.pull_size F x u) (h.pull_size G x v)
      (norm_nonneg _) (by positivity)
    have hz : 0 ≤ pullCost C * ‖F‖ * (pullCost C * ‖G‖) := by positivity
    exact hh.trans ((le_mul_of_one_le_left hz (by norm_num : (1:ℝ) ≤ 2)).trans_eq
      (by ring))
  · intro F G x x' u v _ _
    refine (re_pair_change (pull F x u) (pull G x v) (pull F x' u) (pull G x' v)).trans ?_
    exact (add_le_add
      (mul_le_mul (h.pull_change F x x' u) (h.pull_size G x v) (norm_nonneg _) (by positivity))
      (mul_le_mul (h.pull_size F x' u) (h.pull_change G x x' v) (norm_nonneg _)
        (by positivity))).trans_eq (by ring)

end Froissart.Kernel
