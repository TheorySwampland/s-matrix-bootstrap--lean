module

public import Froissart.State
public import Froissart.KernelParameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed power budget for the physical seed jump

A fixed subcritical growth control suffices even though the physical weight
varies across the transfer interval. The gap also absorbs the extra logarithm
from differentiating the exponent.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.SeedWeight

open Profile (Input X Time)

def budget : ℝ := 2001/2000
def cap : ℝ := 6000^3
def scale (p z : ℝ) := exp (-((p-budget) * (log 4+z)))
def multiplier (p z : ℝ) := scale p z * (1+z)^2

theorem cap_pos : 0 < cap := by norm_num [cap]

theorem log_bounds : log 4 ∈ Icc (0:ℝ) 3 :=
  ⟨log_nonneg (by norm_num),by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]⟩

def good (p : ℝ) := p ∈ Icc (1001/1000:ℝ) (3/2)

theorem good_p (x : X) : good (Rate.p x) :=
  ⟨(Kernel.parameter_power x).1.le,(Kernel.parameter_power x).2.le⟩

variable {p q z t : ℝ}

theorem scale_pos (p z : ℝ) : 0 < scale p z := exp_pos _

theorem multiplier_nonneg (p z : ℝ) : 0 ≤ multiplier p z :=
  mul_nonneg (scale_pos _ _).le (sq_nonneg _)

theorem absorb (hp : good p) (hz : 0 ≤ z) :
    multiplier p z * (1+z) ≤ cap := by
  have h : 1+z ≤ 6000 * exp (z/6000) := by linarith [add_one_le_exp (z/6000)]
  have he : 3*(z/6000) ≤ (p-budget)*(log 4+z) := by
    have ha : (1:ℝ)/2000 ≤ p-budget := by unfold budget; linarith [hp.1]
    have hh := mul_le_mul_of_nonneg_right ha hz
    have hx := mul_nonneg (by linarith : 0 ≤ p-budget) log_bounds.1
    linarith
  rw [multiplier,mul_assoc,← pow_succ,scale,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
  rw [mul_pow,← exp_natCast_mul,mul_comm (exp _),cap]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by norm_num; exact he)) (by norm_num)

theorem size (hp : good p) (hz : 0 ≤ z) : multiplier p z ≤ cap :=
  (le_mul_of_one_le_right (multiplier_nonneg _ _) (by linarith : 1 ≤ 1+z)).trans
    (absorb hp hz)

theorem scale_change {a b : ℝ} (h : a ≤ b) :
    |exp (-a) - exp (-b)| ≤ exp (-a) * (b-a) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h)))]
  have hb := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
  rw [← exp_add,show -a+(a-b) = -b by ring] at hb
  linarith

theorem power_le (hp : good p) (hpq : p ≤ q) (hz : 0 ≤ z) :
    |multiplier p z - multiplier q z| ≤ 3 * cap * |p-q| := by
  have hl := add_nonneg log_bounds.1 hz
  have h := scale_change (mul_le_mul_of_nonneg_right (sub_le_sub_right hpq budget) hl)
  rw [multiplier,multiplier,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (1+z)),
    abs_of_nonpos (sub_nonpos.mpr hpq)]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
  have ha := (mul_le_mul_of_nonneg_left
    (show log 4+z ≤ 3*(1+z) by linarith [log_bounds.2]) (multiplier_nonneg p z)).trans
      ((show multiplier p z * (3 * (1+z)) = 3*(multiplier p z*(1+z)) by ring).le.trans
        (mul_le_mul_of_nonneg_left (absorb hp hz) (by norm_num)))
  unfold multiplier scale at ha
  linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hpq)]

theorem power (hp : good p) (hq : good q) (hz : 0 ≤ z) :
    |multiplier p z - multiplier q z| ≤ 3 * cap * |p-q| := by
  rcases le_total p q with h|h
  · exact power_le hp h hz
  rw [abs_sub_comm,abs_sub_comm p q]
  exact power_le hq h hz

theorem energy_le (hp : good p) (hz : 0 ≤ z) (hzt : z ≤ t) :
    |multiplier p z - multiplier p t| ≤ 3 * cap * |z-t| := by
  have ht := hz.trans hzt
  have ha : 0 ≤ p-budget := by unfold budget; linarith [hp.1]
  have hu : p-budget ≤ 1 := by unfold budget; linarith [hp.2]
  have h₀ : |scale p z - scale p t| ≤ scale p z * (t-z) := by
    refine (scale_change (mul_le_mul_of_nonneg_left (add_le_add le_rfl hzt) ha)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hzt) hu]
  have h₁ : |scale p z - scale p t| * (1+z)^2 ≤ cap*(t-z) := by
    refine (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (size hp hz) (sub_nonneg.mpr hzt)
  have h₂ : scale p t * |(1+z)^2-(1+t)^2| ≤ 2 * cap * (t-z) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+z+(1+t)),
      add_sub_add_left_eq_sub,abs_of_nonpos (sub_nonpos.mpr hzt),neg_sub,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hzt)
    have h := mul_le_mul_of_nonneg_left
      (show 1+z+(1+t) ≤ 2*(1+t)^2 by nlinarith) (scale_pos p t).le
    have h' := size hp ht
    unfold multiplier at h'
    linarith only [h,h']
  rw [show multiplier p z - multiplier p t =
      (scale p z - scale p t)*(1+z)^2 + scale p t*((1+z)^2-(1+t)^2) by unfold multiplier; ring,
    abs_of_nonpos (sub_nonpos.mpr hzt)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (scale_pos _ _),abs_of_nonneg (sq_nonneg (1+z))]
  linarith only [h₁,h₂]

theorem energy (hp : good p) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    |multiplier p z - multiplier p t| ≤ 3 * cap * |z-t| := by
  rcases le_total z t with h|h
  · exact energy_le hp hz h
  rw [abs_sub_comm,abs_sub_comm z t]
  exact energy_le hp ht h

def value (x : X) (z : Time) := (multiplier (Rate.p x) z : ℂ)

theorem norm_value (x : X) (z : Time) : ‖value x z‖ ≤ cap := by
  rw [value, Complex.norm_real,Real.norm_of_nonneg (multiplier_nonneg _ _)]
  exact size (good_p x) z.property

theorem variation {A : ℝ} (hA : Kernel.ParameterBound A)
    (x y : X) (z t : Time) :
    dist (value x z) (value y t) ≤ 3*cap*A * (dist x y + dist z t) := by
  have h := hA.param x y
  have hp := cap_pos
  have h₁ := power (good_p x) (good_p y) z.property
  have h₂ := energy (good_p y) z.property t.property
  rw [value,value,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (multiplier (Rate.p y) z) _).trans ?_
  rw [Subtype.dist_eq z,Real.dist_eq]
  have hx : |Rate.p x-Rate.p y| ≤ A * dist x y := by linarith [abs_nonneg (Kernel.ratio x-Kernel.ratio y)]
  have hz := le_mul_of_one_le_left (abs_nonneg (z.val-t.val)) hA.one
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hx hp.le,mul_le_mul_of_nonneg_left hz hp.le]

theorem exists_bounds : ∃ M : ℝ, Profile.Bounds Profile.eighth value M := by
  obtain ⟨A,hA⟩ := Kernel.exists_parameterBound
  have hp := cap_pos
  have ha := hA.one
  have h₀ : 2*cap ≤ 3*cap*A := by nlinarith
  have hb : 0 ≤ 3*cap*A := by linarith
  have hh (x y : X) (z t : Time) :
      dist (value x z) (value y t) ≤ 3*cap*A*(dist x y + dist z t)^(1/8:ℝ) := by
    have hn : 0 ≤ dist x y + dist z t := by positivity
    rcases le_total (dist x y + dist z t) 1 with h|h
    · refine (variation hA x y z t).trans (mul_le_mul_of_nonneg_left ?_ hb)
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' hn h
        (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1:ℝ)/8 ≤ 1)
    refine (dist_le_norm_add_norm _ _).trans ((add_le_add (norm_value _ _) (norm_value _ _)).trans ?_)
    rw [← two_mul]
    exact h₀.trans (le_mul_of_one_le_right hb (one_le_rpow h (by norm_num)))
  refine ⟨_,hb,fun x z => (norm_value x z).trans (by linarith),?_,?_⟩
  · intro x y z
    simpa only [dist_self,add_zero] using hh x y z z
  intro x z t
  change _ ≤ _ * dist z t ^ (1/8:ℝ)
  simpa only [dist_self,zero_add] using hh x x z t

def factor : Input := exists_bounds.choose_spec.pack

theorem read_factor (x : X) (z : Time) : Profile.read factor x z = value x z := rfl

theorem restore (x : X) (z : Time) :
    Profile.weight x (Profile.energy z) * multiplier (Rate.p x) z =
      Profile.energy z ^ budget := by
  have hz := z.property
  have hy : 0 < Profile.energy z := by unfold Profile.energy; positivity
  have hlog : log (Profile.energy z) = log 4 + z.val := by
    rw [Profile.energy,log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have he : log (Profile.energy z / 4) = z.val := by
    rw [Profile.energy,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),log_exp]
  rw [Profile.weight,multiplier,scale,he,rpow_def_of_pos hy,rpow_def_of_pos hy,hlog]
  have hp : 0 < 1+z.val := by linarith [show 0 ≤ z.val from hz]
  field_simp
  rw [← exp_add]
  congr 1
  ring

theorem lift_factor (F : Input) (x : X) {y : ℝ} (hy : 4 ≤ y) :
    Profile.lift (factor * F) x y =
      (↑(y ^ budget) : ℂ) * Profile.read F x (Profile.variableTime y) := by
  change (Profile.weight x y : ℂ) * (Profile.read factor x (Profile.variableTime y) *
    Profile.read F x (Profile.variableTime y)) = _
  have h := restore x (Profile.variableTime y)
  rw [Profile.energy_variableTime hy] at h
  rw [read_factor,value,← mul_assoc,← Complex.ofReal_mul,h]

/-- Fixed-power representations can be converted without a regularity loss. -/
theorem identifies {B : Trace} (F : Input)
    (h : ∀ x : X, 4 < x.val → ∀ y : ℝ, 4 < y →
      (↑(y^budget) : ℂ) * Profile.read F x (Profile.variableTime y) = transferJump B x y) :
    Profile.Identifies (factor * F) B :=
  fun x hx y hy => (lift_factor F x hy.le).trans (h x hx y hy)

end Froissart.SeedWeight
