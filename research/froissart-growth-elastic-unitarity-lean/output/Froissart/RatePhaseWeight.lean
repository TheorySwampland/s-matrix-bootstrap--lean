module

public import Froissart.RatePhaseCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds after removing the matched power

The active degrees have offsets between five and seven. The wider interval
from four to eight also covers a neighboring energy. All remaining
weights are therefore bounded above and below with a uniform Lipschitz
constant on the full light interval.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy
open scoped Interval

namespace Froissart.Rate

def offset (y : ℝ) (n : ℕ) : ℝ := (n : ℝ) - κ * log y

def phaseWeight (δ x : ℝ) : ℝ := (r x)⁻¹ ^ δ

def phaseCap : ℝ := (r 4)⁻¹ ^ (8 : ℕ)

def extraCost : ℝ := (2/d) / (1-r 18)^2

def principal (y : ℝ) : ℝ := y ^ P₀ * damping y * switch y

def filler (δ x : ℝ) : ℝ := phaseWeight δ x * bump x

def unbuffered (q : ℝ → ℝ → ℝ) (M y δ x : ℝ) : ℝ :=
  phaseWeight δ x * base q M y x

def phaseData (q : ℝ → ℝ → ℝ) (M Λ y δ x : ℝ) : ℝ :=
  unbuffered q M y δ x + Λ * M * filler δ x

variable {q : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {x t y δ C M Λ K : ℝ} {n : ℕ}

theorem offset_mem (hy : 1 ≤ y) (hn : degree y ≤ n) (hn' : n ≤ degree y + 1) :
    offset y n ∈ Icc (4:ℝ) 8 := by
  have h₁ : (degree y : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h₂ : (n:ℝ) ≤ degree y + 1 := by exact_mod_cast hn'
  have hθ := fraction_mem hy
  unfold offset
  constructor <;> linarith [degree_fraction y, hθ.1, hθ.2]

theorem principal_nonneg (hy : 4 ≤ y) : 0 ≤ principal y :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (damping_mem hy).1)
    (switch_mem _).1

theorem phaseCap_pos : 0 < phaseCap := pow_pos (inv_pos.mpr (r_pos 4)) _

theorem extraCost_pos : 0 < extraCost := by
  have hd : 0 < d := by norm_num [d]
  have hp : 0 < 1-r 18 := sub_pos.mpr (r_lt_one (by norm_num [c,d]))
  unfold extraCost
  positivity

theorem phaseWeight_mem (hδ : δ ∈ Icc (4:ℝ) 8) (hx : x ∈ Icc (4:ℝ) 18) :
    phaseWeight δ x ∈ Icc (1:ℝ) phaseCap := by
  have hi := (one_lt_inv₀ (r_pos _)).mpr (r_lt_one (light_support hx).2)
  refine ⟨Real.one_le_rpow hi.le (by linarith [hδ.1]), ?_⟩
  rw [phaseWeight, phaseCap, ← Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le hi.le hδ.2).trans
  rw [Nat.cast_ofNat]
  exact Real.rpow_le_rpow (zero_le_one.trans hi.le)
    (inv_anti₀ (r_pos _) (r_light_bounds hx).1) (by norm_num)

theorem phaseWeight_eq (δ x : ℝ) :
    phaseWeight δ x = exp ((arcosh (c/d) - φ x) * δ) := by
  rw [phaseWeight, Real.rpow_def_of_pos (inv_pos.mpr (r_pos x)), log_inv, r, log_exp,
    φ_eq, neg_neg, sub_sub_cancel]

theorem phaseWeight_lipschitz (hδ : δ ∈ Icc (4:ℝ) 8) (hx : x ∈ Icc (4:ℝ) 18)
    {u : ℝ} (hu : u ∈ Icc (4:ℝ) 18) :
    |phaseWeight δ x - phaseWeight δ u| ≤ 8 * phaseCap * |x-u| := by
  let G := fun x => phaseWeight δ x * (-(1/D x) * δ)
  have hd : ∀ v ∈ Icc (4:ℝ) 18,
      HasDerivWithinAt (phaseWeight δ) (G v) (Icc 4 18) v := by
    intro v hv
    have h := (((hasDerivAt_φ (light_support hv).2).const_sub (arcosh (c/d))).mul_const δ).exp
    unfold G
    rw [show phaseWeight δ = fun x => exp ((arcosh (c/d) - φ x) * δ) from
      funext (phaseWeight_eq δ)]
    exact h.hasDerivWithinAt
  have hb : ∀ v ∈ Icc (4:ℝ) 18, ‖G v‖ ≤ 8 * phaseCap := by
    intro v hv
    have hp := phaseWeight_mem hδ hv
    have hr := one_le_D_light hv
    have hr' := zero_lt_one.trans_le hr
    have h₁ := (div_le_one hr').mpr hr
    have hδ₀ : 0 ≤ δ := by linarith [hδ.1]
    unfold G
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans hp.1),
      abs_of_nonneg hδ₀, abs_of_nonneg (by positivity : 0 ≤ 1/D v), mul_comm 8]
    exact mul_le_mul hp.2 ((mul_le_of_le_one_left hδ₀ h₁).trans hδ.2)
      (by positivity) phaseCap_pos.le
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (4 : ℝ) 18).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hu hx

theorem phaseWeight_holder (hδ : δ ∈ Icc (4:ℝ) 8) (hx : x ∈ Icc (4:ℝ) 18)
    {u : ℝ} (hu : u ∈ Icc (4:ℝ) 18) :
    |phaseWeight δ x - phaseWeight δ u| ≤ 8 * phaseCap * |x-u| ^ eighth := by
  have hC := phaseCap_pos
  rcases le_total |x-u| 1 with h | h
  · exact (phaseWeight_lipschitz hδ hx hu).trans
      (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (abs_nonneg _) h
        (by norm_num [eighth])) (by positivity))
  have h₁ := phaseWeight_mem hδ hx
  have h₂ := phaseWeight_mem hδ hu
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ 8*phaseCap)
    (Real.one_le_rpow h (by norm_num [eighth])))
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem Slice.strip (hg : Slice g C) (hδ : δ ∈ Icc (4:ℝ) 8) :
    Slice (fun x => phaseWeight δ x * g x) (9 * phaseCap * C) := by
  have hC := phaseCap_pos
  have hB := hg.nonneg
  have hp (x : ℝ) (hx : x ∈ Icc (4:ℝ) 18) : |phaseWeight δ x| ≤ phaseCap := by
    have hu := phaseWeight_mem hδ hx
    rw [abs_of_nonneg (zero_le_one.trans hu.1)]
    exact hu.2
  refine ⟨by positivity, by simp [hg.left], by simp [hg.right], ?_, ?_⟩
  · intro x hx
    rw [abs_mul]
    apply (mul_le_mul (hp _ hx) (hg.size _ hx) (abs_nonneg _) hC.le).trans
    exact mul_le_mul_of_nonneg_right (by linarith) hB
  intro x hx u hu
  rw [show phaseWeight δ x * g x - phaseWeight δ u * g u =
    phaseWeight δ x * (g x - g u) + (phaseWeight δ x - phaseWeight δ u) * g u by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply le_trans (add_le_add
    (mul_le_mul (hp _ hx) (hg.holder _ hx _ hu) (abs_nonneg _) hC.le)
    (mul_le_mul (phaseWeight_holder hδ hx hu) (hg.size _ hu) (abs_nonneg _) (by positivity)))
  exact le_of_eq (by ring)

theorem MaskBound.filler_slice (hK : MaskBound K) (hδ : δ ∈ Icc (4:ℝ) 8) :
    Slice (filler δ) (9 * phaseCap * K) := hK.bump.strip hδ

theorem Auxiliary.unbuffered_slice (h : Auxiliary q M) (hK : MaskBound K) (hy : 4 ≤ y)
    (hδ : δ ∈ Icc (4:ℝ) 8) :
    Slice (unbuffered q M y δ) (9 * phaseCap * (baseCost K * M)) :=
  (h.base_slice hK hy).strip hδ

theorem Auxiliary.phaseData_slice (h : Auxiliary q M) (hK : MaskBound K)
    (hy : 4 ≤ y) (hΛ : 0 ≤ Λ) (hδ : δ ∈ Icc (4:ℝ) 8) :
    Slice (phaseData q M Λ y δ)
      (9 * phaseCap * (baseCost K * M) + Λ*M*(9 * phaseCap * K)) :=
  (h.unbuffered_slice hK hy hδ).add ((hK.filler_slice hδ).scale (mul_nonneg hΛ h.nonneg))

theorem Auxiliary.phaseData_core (h : Auxiliary q M) (hy : 4 ≤ y)
    (ht : t ∈ Icc (4:ℝ) 17) (hδ : δ ∈ Icc (4:ℝ) 8) (Λ : ℝ) :
    |phaseData q M Λ y δ t| ≤ phaseCap * M := by
  have ht' : t ∈ Icc (4:ℝ) 18 := ⟨ht.1, by linarith [ht.2]⟩
  have hr := phaseWeight_mem hδ ht'
  rw [phaseData, unbuffered, base, corePoint_eq ht, cusp_zero ht.2,
    taper_one (by linarith [ht.2] : t ≤ 35/2), filler,
    bump_left (by linarith [ht.2] : t ≤ 282/16)]
  simp only [mul_zero, add_zero, one_mul, abs_mul]
  rw [abs_of_nonneg (zero_le_one.trans hr.1)]
  exact mul_le_mul hr.2 (h.size y hy _ ⟨ht.1,by linarith [ht.2]⟩) (abs_nonneg _) phaseCap_pos.le

theorem matched_weight (hy : 0 < y) (n : ℕ) (x : ℝ) :
    y ^ p x = y ^ P₀ * r x ^ n * phaseWeight (offset y n) x := by
  have hr := r_pos x
  rw [phaseWeight, offset, ← Real.rpow_natCast (r x) n, Real.rpow_def_of_pos hy,
    Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hr,
    Real.rpow_def_of_pos (inv_pos.mpr hr), ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [p, φ, Real.log_div hr.ne' (r_pos 0).ne', P₀, one_div, log_inv, log_inv]
  ring

theorem phase_match (q : ℝ → ℝ → ℝ) (M Λ : ℝ) (hy : 4 ≤ y) (n : ℕ) (x : ℝ) :
    weighted (extended q M Λ) y x =
      principal y * r x ^ n * phaseData q M Λ y (offset y n) x := by
  rw [weighted_eq _ hy, matched_weight (by linarith : 0 < y) n x]
  unfold principal damping extended phaseData unbuffered filler
  ring

theorem phaseExtra_mem (ht : t ≤ 18) (hx : x ∈ Icc (4:ℝ) 18) (n : ℕ) :
    phaseExtra n t x ∈ Icc 0 extraCost := by
  have hd : 0 < d := by norm_num [d]
  have hp := r_pos x
  have hlt := r_lt_one (light_support hx).2
  have hr := r_pos t
  have hr' : r t < 1 := r_lt_one (by unfold c d; linarith)
  have hb : 0 < 1-r 18 := sub_pos.mpr (r_lt_one (by norm_num [c,d]))
  have hT := tailCoeff_nonneg n x
  have hden := phase_denominator_pos hx ht
  refine ⟨div_nonneg (mul_nonneg hT hr.le) hden.le, ?_⟩
  let S := ∑ j ∈ Finset.range n, (r x ^ 2) ^ j
  have hs : 0 ≤ S := by unfold S; positivity
  have hsq : r x ^ 2 ≤ r 18 := by
    rw [sq]
    exact (mul_le_of_le_one_right hp.le hlt.le).trans (r_light_bounds hx).2
  have hs' : S * (1-r 18) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) hs)
    unfold S
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have hc : tailCoeff n x ≤ (2/d)/(1-r 18) := by
    rw [tailCoeff, le_div_iff₀ hb, mul_assoc]
    change 2 / d * r x ^ 2 * (S * (1-r 18)) ≤ _
    apply le_trans (mul_le_of_le_one_right (by positivity) hs')
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hlt.le)
  unfold phaseExtra extraCost
  rw [sq (1-r 18), div_mul_eq_div_div]
  exact div_le_div₀ (by positivity) ((mul_le_of_le_one_right hT hr'.le).trans hc)
    hb (phase_denominator hx ht)

theorem extraIntegral_nonneg (ht : t ≤ 18) (hg : ∀ x ∈ Icc (4:ℝ) 18, 0 ≤ g x) (n : ℕ) :
    0 ≤ extraIntegral g n t :=
  intervalIntegral.integral_nonneg (by norm_num)
    (fun x hx => mul_nonneg (hg _ hx) (phaseExtra_mem ht hx n).1)

theorem extraIntegral_le (ht : t ≤ 18) (hg : Slice g C) (n : ℕ) :
    |extraIntegral g n t| ≤ 14 * C * extraCost := by
  have h (x : ℝ) (hx : x ∈ Ι (4:ℝ) 18) : ‖g x * phaseExtra n t x‖ ≤ C * extraCost := by
    rw [uIoc_of_le (by norm_num : (4:ℝ) ≤ 18)] at hx
    have hx' := Ioc_subset_Icc_self hx
    have hp := phaseExtra_mem ht hx' n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp.1]
    exact mul_le_mul (hg.size x hx') hp.2 hp.1 hg.nonneg
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 18-4)] at hi
  exact hi.trans_eq (by ring)

end Froissart.Rate
