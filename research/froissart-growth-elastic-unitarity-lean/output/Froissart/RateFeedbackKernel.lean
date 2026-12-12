module

public import Froissart.RateFeedbackWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial modulus and the reflected transfer

The response is uniformly Hölder on the entire negative axis as well as
the closed light interval. At a reflected transfer, one power of the root
pays for an unbounded energy displacement. The other powers stay in a
strictly smaller disk, independently of the degree.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy
open scoped Interval

namespace Froissart.Rate

def rootCost : ℝ := (2/d) / (1 - r 18)

def extraOsc : ℝ := rootCost^2 / (1-r 18)^2 + 2 * extraCost

def responseSpace : ℝ := factor eighth + 14 * extraOsc

variable {x t u y v C : ℝ} {g : ℝ → ℝ} {n : ℕ}

theorem rootGap_pos : 0 < 1-r 18 := sub_pos.mpr (r_lt_one (by norm_num [c,d]))

theorem rootCost_pos : 0 < rootCost :=
  div_pos (by norm_num [d]) rootGap_pos

theorem extraOsc_pos : 0 < extraOsc := by
  have h := extraCost_pos
  unfold extraOsc
  positivity

theorem responseSpace_nonneg : 0 ≤ responseSpace :=
  add_nonneg (factor_nonneg _) (mul_nonneg (by norm_num) extraOsc_pos.le)

theorem r_le_eighteen (ht : t ≤ 18) : r t ≤ r 18 :=
  r_strictMono.monotoneOn (show t < c-d by unfold c d; linarith)
    (show (18:ℝ) < c-d by norm_num [c,d]) ht

theorem r_relative (ht : t ≤ 18) (hu : u ≤ 18) :
    |r t - r u| ≤ rootCost * r t * |t-u| := by
  have hd : 0 < d := by norm_num [d]
  have hp := r_pos t
  have hq := r_pos u
  have hq' : r u ≤ 1 := (r_le_eighteen hu).trans (sub_nonneg.mp rootGap_pos.le)
  have hden : 1-r 18 ≤ 1-r u*r t :=
    sub_le_sub_left ((mul_le_of_le_one_left hp.le hq').trans (r_le_eighteen ht)) _
  have he := congrArg abs (r_diff (x := t) (t := u)
    (by unfold c d; linarith) (by unfold c d; linarith))
  simp only [abs_mul, abs_of_pos hp, abs_of_pos hq, abs_of_pos hd, abs_of_pos (rootGap_pos.trans_le hden),
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  apply le_of_mul_le_mul_right _ rootGap_pos
  calc
    _ ≤ |r t - r u| * (1 - r u*r t) := mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    _ = 2 / d * r t * |t-u| * r u := by
      field_simp
      linarith only [he]
    _ ≤ 2 / d * r t * |t-u| := mul_le_of_le_one_right (by positivity) hq'
    _ = _ := by
      have := rootGap_pos
      unfold rootCost
      field_simp

theorem r_absolute (ht : t ≤ 18) (hu : u ≤ 18) : |r t-r u| ≤ rootCost * |t-u| := by
  have h := (r_le_eighteen ht).trans (sub_nonneg.mp rootGap_pos.le)
  exact (r_relative ht hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right rootCost_pos.le h) (abs_nonneg _))

theorem tailCoeff_cap (hx : x ∈ Icc (4:ℝ) 18) (n : ℕ) : tailCoeff n x ≤ rootCost := by
  have hd : 0 < d := by norm_num [d]
  have hlt := r_lt_one (light_support hx).2
  have hr := r_pos x
  have hsq : r x ^ 2 ≤ r 18 := by
    rw [sq]
    exact (mul_le_of_le_one_right hr.le hlt.le).trans (r_light_bounds hx).2
  let S := ∑ j ∈ Finset.range n, (r x ^ 2)^j
  have hS : 0 ≤ S := by unfold S; positivity
  have he : S * (1-r 18) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) hS)
    unfold S
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  rw [rootCost, le_div_iff₀ rootGap_pos, tailCoeff, mul_assoc]
  change 2/d * r x ^ 2 * (S * (1-r 18)) ≤ _
  apply le_trans (mul_le_of_le_one_right (by positivity) he)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hlt.le)

theorem phaseExtra_holder (hx : x ∈ Icc (4:ℝ) 18) (ht : t ≤ 18) (hu : u ≤ 18) (n : ℕ) :
    |phaseExtra n t x - phaseExtra n u x| ≤ extraOsc * |t-u| ^ eighth := by
  have hg := rootGap_pos
  have hc := rootCost_pos
  have he := extraCost_pos
  have h₁ := phase_denominator_pos hx ht
  have h₂ := phase_denominator_pos hx hu
  rcases le_total |t-u| 1 with h | h
  · have hden : (1-r 18)^2 ≤ (1-r t*r x) * (1-r u*r x) := by
      rw [sq]
      exact mul_le_mul (phase_denominator hx ht) (phase_denominator hx hu) hg.le h₁.le
    have hnum : tailCoeff n x * r t * (1-r u*r x) - (1-r t*r x)*(tailCoeff n x * r u) =
        tailCoeff n x * (r t-r u) := by ring
    rw [phaseExtra, phaseExtra, div_sub_div _ _ h₁.ne' h₂.ne', hnum, abs_div, abs_mul,
      abs_of_pos (mul_pos h₁ h₂), abs_of_nonneg (tailCoeff_nonneg n x)]
    calc
      _ ≤ (rootCost * (rootCost * |t-u|)) / (1-r 18)^2 :=
        div_le_div₀ (by positivity)
          (mul_le_mul (tailCoeff_cap hx n) (r_absolute ht hu) (abs_nonneg _) hc.le)
          (by positivity) hden
      _ = rootCost^2 / (1-r 18)^2 * |t-u| := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * extraCost))
        (Real.self_le_rpow_of_le_one (abs_nonneg _) h (by norm_num [eighth]))
        (abs_nonneg _) extraOsc_pos.le
  · have hp := phaseExtra_mem ht hx n
    have hq := phaseExtra_mem hu hx n
    apply le_trans _ (le_mul_of_one_le_right extraOsc_pos.le
      (Real.one_le_rpow h (by norm_num [eighth])))
    apply le_trans _ (le_add_of_nonneg_left
      (by positivity : 0 ≤ rootCost^2 / (1-r 18)^2))
    rw [abs_le]
    constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]

theorem Slice.response_space (hg : Slice g C) (ht : t ≤ 18) (hu : u ≤ 18) (n : ℕ) :
    dist (response g n t) (response g n u) ≤ responseSpace * C * |t-u| ^ eighth := by
  have hb := hg.regular.bank_holder true t (real_side true t) u (real_side true u)
  rw [dist_eq_norm (t:ℂ), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
  have h (x : ℝ) (hx : x ∈ Ι (4:ℝ) 18) :
      ‖g x * phaseExtra n t x - g x * phaseExtra n u x‖ ≤ C * (extraOsc * |t-u| ^ eighth) := by
    rw [uIoc_of_le (by norm_num : (4:ℝ) ≤ 18)] at hx
    have hx' := Ioc_subset_Icc_self hx
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hg.size x hx') (phaseExtra_holder hx' ht hu n) (abs_nonneg _) hg.nonneg
  have he := intervalIntegral.norm_integral_le_of_norm_le_const h
  have h₁ : IntervalIntegrable (fun x => g x * phaseExtra n t x) volume 4 18 :=
    (hg.continuous.mul (phaseExtra_continuous ht n)).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable (fun x => g x * phaseExtra n u x) volume 4 18 :=
    (hg.continuous.mul (phaseExtra_continuous hu n)).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_sub h₁ h₂,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 18-4)] at he
  unfold response
  apply (dist_add_add_le _ _ _ _).trans
  rw [dist_eq_norm ((extraIntegral g n t:ℝ):ℂ), ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact (add_le_add hb he).trans_eq (by unfold responseSpace; ring)

def reflected (y t : ℝ) : ℝ := 4-t-y

def reflectionRatio (y t : ℝ) : ℝ := r (reflected y t) / r t

def ratioCap : ℝ := r 0 / r 4

def ratioGain : ℝ := (1-ratioCap)⁻¹

def ratioSpace : ℝ := 2 * rootCost / (r 4)^2 * ratioGain + 2

def ratioEnergy : ℝ := rootCost / r 4 * ratioGain

theorem ratioCap_lt : ratioCap < 1 :=
  (div_lt_one (r_pos 4)).mpr
    (r_strictMono (by norm_num [c,d]) (by norm_num [c,d]) (by norm_num))

theorem ratioGain_pos : 0 < ratioGain := inv_pos.mpr (sub_pos.mpr ratioCap_lt)

theorem ratioSpace_pos : 0 < ratioSpace := by
  have hc := rootCost_pos
  have hr := r_pos 4
  have hg := ratioGain_pos
  unfold ratioSpace
  positivity

theorem ratioEnergy_pos : 0 < ratioEnergy :=
  mul_pos (div_pos rootCost_pos (r_pos 4)) ratioGain_pos

theorem reflected_nonpos (hy : 4 ≤ y) (ht : 4 ≤ t) : reflected y t ≤ 0 := by
  unfold reflected
  linarith

theorem reflectionRatio_mem (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    reflectionRatio y t ∈ Icc 0 ratioCap :=
  ⟨(div_pos (r_pos _) (r_pos _)).le, div_le_div₀ (r_pos 0).le
    (r_le_zero (reflected_nonpos hy ht.1)) (r_pos 4) (r_light_bounds ht).1⟩

theorem reflectionRatio_pow (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) (n : ℕ) :
    reflectionRatio y t ^ n ∈ Icc (0:ℝ) 1 := by
  have hr := reflectionRatio_mem hy ht
  exact ⟨pow_nonneg hr.1 _, pow_le_one₀ hr.1 (hr.2.trans ratioCap_lt.le)⟩

theorem reflected_root (hy : 4 ≤ y) (ht : 4 ≤ t) : r (reflected y t) * y ≤ 1 := by
  have h := reflected_nonpos hy ht
  have hr := r_pos (reflected y t)
  have hp := pow_le_one₀ hr.le (r_le_zero h |>.trans (r_lt_one (by norm_num [c,d])).le) (n := 2)
  have he := r_equation (show reflected y t ≤ c-d from h.trans (by norm_num [c,d]))
  have h₁ : y ≤ c - reflected y t := by unfold c reflected; linarith
  unfold d at he
  linarith only [hp, he, mul_le_mul_of_nonneg_right h₁ hr.le]

theorem attenuated_displacement (hy : 4 ≤ y) (hv : y ≤ v) (ht : t ∈ Icc (4:ℝ) 18)
    (hn : 1 ≤ n) :
    reflectionRatio v t ^ n * |reflected v t - reflected y t| ^ eighth ≤
      (r 4)⁻¹ * log (v/y) ^ eighth := by
  have hy₀ : 0 < y := by linarith
  have hv₀ := hy₀.trans_le hv
  have hl := Real.log_nonneg ((one_le_div hy₀).mpr hv)
  have hr := reflectionRatio_mem (hy.trans hv) ht
  have hp : reflectionRatio v t ^ n * v ≤ (r 4)⁻¹ := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one hr.1 (hr.2.trans ratioCap_lt.le) (Nat.one_le_iff_ne_zero.mp hn)) hv₀.le)
    rw [reflectionRatio, div_mul_eq_mul_div, ← one_div]
    exact div_le_div₀ zero_le_one (reflected_root (hy.trans hv) ht.1)
      (r_pos 4) (r_light_bounds ht).1
  have he : |reflected v t - reflected y t| ≤ v * log (v/y) := by
    rw [reflected,reflected,show (4-t-v)-(4-t-y) = -(v-y) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hv)]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos hv₀ hy₀)) hv₀.le)
    rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hv₀.ne']
  apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) he
    (by norm_num [eighth] : 0 ≤ eighth)) (pow_nonneg hr.1 n))
  rw [Real.mul_rpow hv₀.le hl, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ v) (by norm_num [eighth])) (pow_nonneg hr.1 n)) hp

/-- The geometric comparison is independent of the integer degree. -/
theorem ratio_power_lipschitz {a b : ℝ} (ha : a ∈ Icc 0 ratioCap) (hb : b ∈ Icc 0 ratioCap)
    (n : ℕ) : |a^n - b^n| ≤ ratioGain * |a-b| := by
  have hc := ha.1.trans ha.2
  have h (k : ℕ) (_ : k ∈ Finset.range n) : |a ^ k * b ^ (n-1-k)| ≤ ratioCap ^ k := by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb.1 _))]
    exact (mul_le_of_le_one_right (pow_nonneg ha.1 _)
      (pow_le_one₀ hb.1 (hb.2.trans ratioCap_lt.le))).trans (pow_le_pow_left₀ ha.1 ha.2 _)
  have hsum : (∑ k ∈ Finset.range n, ratioCap ^ k) ≤ ratioGain := by
    rw [ratioGain, ← one_div, le_div_iff₀ (sub_pos.mpr ratioCap_lt), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hc _)
  rw [← geom_sum₂_mul, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans hsum)

theorem ratio_space (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) (hu : u ∈ Icc (4:ℝ) 18)
    (n : ℕ) : |reflectionRatio y t ^ n - reflectionRatio y u ^ n| ≤
      ratioSpace * |t-u| ^ eighth := by
  have h₁ := reflectionRatio_mem hy ht
  have h₂ := reflectionRatio_mem hy hu
  have hg := ratioGain_pos
  have hc := rootCost_pos
  have h₄ := r_pos 4
  rcases le_total |t-u| 1 with h | h
  · have hrt := reflected_nonpos hy ht.1
    have hru := reflected_nonpos hy hu.1
    have h₃ := r_absolute (hrt.trans (by norm_num : (0:ℝ) ≤ 18)) (hru.trans (by norm_num))
    rw [show reflected y t - reflected y u = -(t-u) by unfold reflected; ring, abs_neg] at h₃
    have ht₁ := (r_le_eighteen hu.2).trans (sub_nonneg.mp rootGap_pos.le)
    have hu₁ := (r_le_zero hru).trans (r_lt_one (by norm_num [c,d])).le
    apply (ratio_power_lipschitz h₁ h₂ n).trans
    have hratio : |reflectionRatio y t - reflectionRatio y u| ≤
        2 * rootCost * |t-u| / r 4 ^ 2 := by
      rw [reflectionRatio, reflectionRatio, div_sub_div _ _ (r_pos _).ne' (r_pos _).ne',
        abs_div, abs_of_pos (mul_pos (r_pos t) (r_pos u))]
      apply div_le_div₀ (by positivity) _ (by positivity)
        (by rw [sq]; exact mul_le_mul (r_light_bounds ht).1 (r_light_bounds hu).1 h₄.le (r_pos _).le)
      rw [show r (reflected y t) * r u - r t * r (reflected y u) =
        (r (reflected y t) - r (reflected y u)) * r u +
        (r u - r t) * r (reflected y u) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (r_pos u), abs_of_pos (r_pos _), abs_sub_comm (r u)]
      apply le_trans (add_le_add
        ((mul_le_of_le_one_right (abs_nonneg _) ht₁).trans h₃)
        ((mul_le_of_le_one_right (abs_nonneg _) hu₁).trans (r_absolute ht.2 hu.2)))
      exact le_of_eq (by ring)
    apply le_trans (mul_le_mul_of_nonneg_left hratio hg.le)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      (Real.self_le_rpow_of_le_one (abs_nonneg _) h (by norm_num [eighth]))
      (abs_nonneg _) ratioSpace_pos.le)
  have ha := reflectionRatio_pow hy ht n
  have hb := reflectionRatio_pow hy hu n
  apply le_trans _ (le_mul_of_one_le_right ratioSpace_pos.le
    (Real.one_le_rpow h (by norm_num [eighth])))
  apply le_trans _ (le_add_of_nonneg_left
    (by positivity : 0 ≤ 2 * rootCost / (r 4)^2 * ratioGain))
  rw [abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem ratio_energy (hy : 4 ≤ y) (hv : y ≤ v) (ht : t ∈ Icc (4:ℝ) 18) (n : ℕ) :
    |reflectionRatio v t ^ n - reflectionRatio y t ^ n| ≤ ratioEnergy * log (v/y) := by
  have hy₀ : 0 < y := by linarith
  have hv₀ := hy₀.trans_le hv
  have hl := Real.log_nonneg ((one_le_div hy₀).mpr hv)
  have h₁ := reflectionRatio_mem (hy.trans hv) ht
  have h₂ := reflectionRatio_mem hy ht
  have hc := rootCost_pos
  have he : |reflected v t - reflected y t| ≤ v * log (v/y) := by
    rw [reflected, reflected, show (4-t-v)-(4-t-y) = -(v-y) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hv)]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos hv₀ hy₀)) hv₀.le)
    rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hv₀.ne']
  have hr : |r (reflected v t) - r (reflected y t)| ≤ rootCost * log (v/y) := by
    have hp := r_pos (reflected v t)
    apply (r_relative ((reflected_nonpos (hy.trans hv) ht.1).trans (by norm_num : (0:ℝ) ≤ 18))
      ((reflected_nonpos hy ht.1).trans (by norm_num))).trans
    apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
    rw [← mul_assoc, mul_assoc rootCost (r _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc.le (reflected_root (hy.trans hv) ht.1)) hl
  apply (ratio_power_lipschitz h₁ h₂ n).trans
  rw [reflectionRatio, reflectionRatio, ← sub_div, abs_div, abs_of_pos (r_pos t)]
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hr (r_pos _)
    (r_light_bounds ht).1) ratioGain_pos.le) (le_of_eq (by unfold ratioEnergy; ring))

end Froissart.Rate
