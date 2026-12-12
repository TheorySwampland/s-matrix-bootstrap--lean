module

public import Froissart.RateSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extending the deweighted auxiliary core

The onset at 17 is Hölder, including the value at 17. The energy switch
multiplies the entire base and buffer. Exact support makes this identical
to applying it only to the fixed terms and makes the extension affine
with constants fixed before choosing a row.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Rate

/-- The input uses the physical variables in the order energy, transfer.
Its spatial support is the closed band 4 ≤ x ≤ 35/2. -/
structure Auxiliary (q : ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  zero : ∀ y : ℝ, 4 ≤ y → q y 4 = 0
  support : ∀ y : ℝ, 4 ≤ y → ∀ x ∈ Ioc (4:ℝ) (35/2), y ≤ 16*x/(x-4) → q y x = 0
  size : ∀ y : ℝ, 4 ≤ y → ∀ x ∈ Icc (4 : ℝ) (35/2), |q y x| ≤ M
  holder : ∀ y : ℝ, 4 ≤ y → ∀ x ∈ Icc (4 : ℝ) (35/2), ∀ u ∈ Icc (4 : ℝ) (35/2),
    |q y x - q y u| ≤ M * |x-u| ^ eighth
  relative : ∀ y : ℝ, 4 ≤ y → ∀ v : ℝ, y ≤ v → v ≤ 2*y →
    ∀ x ∈ Icc (4 : ℝ) (35/2), |q v x - q y x| ≤ M * log (v/y) ^ eighth

def CorePositive (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 4 ≤ y → ∀ x ∈ Icc (4 : ℝ) 17, 0 ≤ q y x

def corePoint (x : ℝ) : ℝ := projIcc 4 17 (by norm_num) x

def base (q : ℝ → ℝ → ℝ) (M y x : ℝ) : ℝ :=
  taper x * (q y (corePoint x) + M * cusp x)

def extended (q : ℝ → ℝ → ℝ) (M Λ y x : ℝ) : ℝ :=
  switch y * (base q M y x + Λ * M * bump x)

def baseCost (K : ℝ) : ℝ := 2 + 2*K

def extensionCost (K Λ : ℝ) : ℝ := baseCost K + Λ * K

variable {q q' : ℝ → ℝ → ℝ} {y v x u M M' K Λ : ℝ}

theorem corePoint_mem (x : ℝ) : corePoint x ∈ Icc (4 : ℝ) 17 :=
  (projIcc 4 17 (by norm_num) x).property

theorem corePoint_band (x : ℝ) : corePoint x ∈ Icc (4 : ℝ) (35/2) :=
  ⟨(corePoint_mem x).1,(corePoint_mem x).2.trans (by norm_num)⟩

theorem corePoint_eq (hx : x ∈ Icc (4 : ℝ) 17) : corePoint x = x := by
  rw [corePoint, projIcc_of_mem _ hx]

theorem corePoint_right (hx : 17 ≤ x) : corePoint x = 17 := by
  rw [corePoint, projIcc_of_right_le _ hx]

theorem Auxiliary.dormant (h : Auxiliary q M) (hy : 4 ≤ y) (hy' : y ≤ 560/27)
    (hx : x ∈ Icc (4:ℝ) (35/2)) : q y x = 0 := by
  rcases eq_or_lt_of_le hx.1 with he | he
  · rw [← he, h.zero _ hy]
  apply h.support _ hy _ ⟨he,hx.2⟩
  exact hy'.trans ((le_div_iff₀ (sub_pos.mpr he)).mpr (by linarith [hx.2]))

theorem Auxiliary.switch_exact (h : Auxiliary q M) (hy : 4 ≤ y)
    (hx : x ∈ Icc (4:ℝ) (35/2)) : switch y * q y x = q y x := by
  rcases le_total y (560/27) with hp | hp
  · rw [h.dormant hy hp hx, mul_zero]
  rw [switch_high hp, one_mul]

theorem Auxiliary.affine (h : Auxiliary q M) (hy : 4 ≤ y) (x Λ : ℝ) :
    extended q M Λ y x = taper x * q y (corePoint x) +
      M * switch y * (taper x * cusp x + Λ * bump x) := by
  unfold extended base
  linear_combination taper x * h.switch_exact hy (corePoint_band x)

/-- All fixed terms cancel between inputs from the same ball. -/
theorem Auxiliary.difference (h : Auxiliary q M) (h' : Auxiliary q' M)
    (hy : 4 ≤ y) (x Λ : ℝ) :
    extended q M Λ y x - extended q' M Λ y x = taper x * (q y (corePoint x) - q' y (corePoint x)) := by
  rw [h.affine hy, h'.affine hy]
  ring

theorem Auxiliary.agree (h : Auxiliary q M) (hy : 4 ≤ y)
    (hx : x ∈ Icc (4:ℝ) 17) (Λ : ℝ) : extended q M Λ y x = q y x := by
  rw [h.affine hy, corePoint_eq hx, taper_one (by linarith [hx.2] : x ≤ 35/2),
    cusp_zero hx.2, bump_left (by linarith [hx.2] : x ≤ 282/16)]
  ring

theorem Auxiliary.majorant (h : Auxiliary q M) (hy : 4 ≤ y)
    (hx : x ∈ Icc (17:ℝ) (35/2)) (Λ : ℝ) : q y x ≤ extended q M Λ y x := by
  have hx' : x ∈ Icc (4:ℝ) (35/2) := ⟨by linarith [hx.1],hx.2⟩
  have hin : x ∈ Icc (4:ℝ) 18 := ⟨hx'.1,by linarith [hx.2]⟩
  rw [h.affine hy, corePoint_right hx.1, taper_one hx.2, bump_left (by linarith [hx.2] : x ≤ 282/16)]
  simp only [mul_zero, add_zero, one_mul]
  rcases le_total y (560/27) with he | he
  · rw [h.dormant hy he hx', h.dormant hy he (by norm_num : (17:ℝ) ∈ Icc (4:ℝ) (35/2)), zero_add]
    exact mul_nonneg (mul_nonneg h.nonneg (switch_mem y).1) (cusp_mem hin).1
  rw [switch_high he, mul_one, cusp, max_eq_left hx.1]
  have hh := (le_abs_self _).trans (h.holder y hy x hx' 17 (by norm_num))
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hh
  linarith

theorem Auxiliary.base_positive (h : Auxiliary q M) (hq : CorePositive q) (hy : 4 ≤ y)
    (hx : x ∈ Icc (4:ℝ) 18) : 0 ≤ base q M y x :=
  mul_nonneg (taper_mem _).1 (add_nonneg (hq _ hy _ (corePoint_mem _))
    (mul_nonneg h.nonneg (cusp_mem hx).1))

theorem Auxiliary.extended_positive (h : Auxiliary q M) (hq : CorePositive q)
    (hΛ : 0 ≤ Λ) (hy : 4 ≤ y) (hx : x ∈ Icc (4:ℝ) 18) : 0 ≤ extended q M Λ y x :=
  mul_nonneg (switch_mem y).1 (add_nonneg (h.base_positive hq hy hx)
    (mul_nonneg (mul_nonneg hΛ h.nonneg) (bump_mem _).1))

theorem Auxiliary.weighted_agree (h : Auxiliary q M) (hy : 4 ≤ y)
    (hx : x ∈ Icc (4:ℝ) 17) (Λ : ℝ) :
    weighted (extended q M Λ) y x = weighted q y x := by
  rw [weighted_eq _ hy, weighted_eq _ hy, h.agree hy hx]

theorem Auxiliary.weighted_majorant (h : Auxiliary q M) (hy : 4 ≤ y)
    (hx : x ∈ Icc (17:ℝ) (35/2)) (Λ : ℝ) :
    weighted q y x ≤ weighted (extended q M Λ) y x := by
  have hy' : 0 < y := by linarith
  rw [weighted_eq _ hy, weighted_eq _ hy]
  exact mul_le_mul_of_nonneg_left (h.majorant hy hx Λ) (by positivity)

theorem Auxiliary.weighted_positive (h : Auxiliary q M) (hq : CorePositive q) (hΛ : 0 ≤ Λ)
    (hy : 4 ≤ y) (hx : x ∈ Icc (4:ℝ) 18) :
    0 ≤ weighted (extended q M Λ) y x := by
  have hy' : 0 < y := by linarith
  rw [weighted_eq _ hy]
  exact mul_nonneg (by positivity) (h.extended_positive hq hΛ hy hx)

/-- The delayed interval has room on both sides of the prescribed value 144/7. -/
theorem delay_extended (q : ℝ → ℝ → ℝ) (M Λ : ℝ) :
    DelayedRows (weighted (extended q M Λ)) switchStart := by
  intro y hy hs x _
  have hm : max 4 y ≤ switchStart := max_le (by norm_num [switchStart]) hs
  rw [weighted, damped, extended, switch_low (hy.trans_le (le_max_right _ _)) hm,
    zero_mul, mul_zero, mul_zero]

theorem delay_target (q : ℝ → ℝ → ℝ) (M Λ : ℝ) :
    DelayedRows (weighted (extended q M Λ)) (144/7) :=
  fun _ hy hy' => delay_extended q M Λ _ hy (hy'.trans (by norm_num [switchStart]))

theorem MaskBound.baseCost_nonneg (hK : MaskBound K) : 0 ≤ baseCost K := by
  unfold baseCost
  linarith [hK.one]

theorem MaskBound.extensionCost_ge (hK : MaskBound K) (hΛ : 0 ≤ Λ) :
    2 + Λ ≤ extensionCost K Λ := by
  unfold extensionCost baseCost
  linarith [hK.one, mul_le_mul_of_nonneg_left hK.one hΛ]

theorem Auxiliary.base_size (h : Auxiliary q M) (hy : 4 ≤ y) (hx : x ∈ Icc (4:ℝ) 18) :
    |base q M y x| ≤ 2 * M := by
  rw [base, abs_mul, abs_of_nonneg (taper_mem _).1]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (taper_mem _).2)
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg h.nonneg (cusp_mem hx).1), two_mul]
  exact add_le_add (h.size _ hy _ (corePoint_band _))
    (mul_le_of_le_one_right h.nonneg (cusp_mem hx).2)

theorem Auxiliary.base_slice (h : Auxiliary q M) (hK : MaskBound K) (hy : 4 ≤ y) :
    Slice (base q M y) (baseCost K * M) := by
  have hM := h.nonneg
  have hK₀ := zero_le_one.trans hK.one
  refine ⟨mul_nonneg hK.baseCost_nonneg hM, ?_, ?_, ?_, ?_⟩
  · rw [base, corePoint_eq (by norm_num : (4:ℝ) ∈ Icc (4:ℝ) 17), h.zero y hy,
      cusp_zero (by norm_num : (4:ℝ) ≤ 17), mul_zero, add_zero, mul_zero]
  · rw [base, taper_zero (by norm_num : 141/8 ≤ (18:ℝ)), zero_mul]
  · intro x hx
    exact (h.base_size hy hx).trans (mul_le_mul_of_nonneg_right
      (by unfold baseCost; linarith) hM)
  intro x hx u hu
  let F := fun z => q y (corePoint z) + M * cusp z
  have hF : |F u| ≤ 2 * M := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (mul_nonneg hM (cusp_mem hu).1), two_mul]
    exact add_le_add (h.size _ hy _ (corePoint_band u))
      (mul_le_of_le_one_right hM (cusp_mem hu).2)
  have hq : |q y (corePoint x) - q y (corePoint u)| ≤ M * |x-u| ^ eighth := by
    apply (h.holder y hy _ (corePoint_band x) _ (corePoint_band u)).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (Set.abs_projIcc_sub_projIcc (by norm_num : (4:ℝ) ≤ 17)) (by norm_num [eighth])) hM
  have hΔ : |F x - F u| ≤ 2 * M * |x-u| ^ eighth := by
    unfold F
    rw [add_sub_add_comm, ← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hM]
    exact (add_le_add hq (mul_le_mul_of_nonneg_left (cusp_holder x u) hM)).trans_eq (by ring)
  have he : base q M y x - base q M y u =
      taper x * (F x - F u) + (taper x - taper u) * F u := by
    change taper x * F x - taper u * F u = _
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (taper_mem x).1]
  apply le_trans (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (taper_mem x).2).trans hΔ)
    (mul_le_mul (hK.taper x u) hF (abs_nonneg _) (by positivity)))
  exact le_of_eq (by unfold baseCost; ring)

theorem Auxiliary.extended_slice (h : Auxiliary q M) (hK : MaskBound K)
    (hΛ : 0 ≤ Λ) (hy : 4 ≤ y) :
    Slice (extended q M Λ y) (extensionCost K Λ * M) := by
  have hM := h.nonneg
  have hp := (h.base_slice hK hy).add (hK.bump.scale (mul_nonneg hΛ hM))
  have hcost := hp.nonneg
  apply (hp.scale (switch_mem y).1).mono
  exact (mul_le_of_le_one_left hcost (switch_mem y).2).trans_eq
    (by unfold extensionCost; ring)

/-- Stronger, separate energy modulus on the auxiliary band. -/
def CoreQuarter (q : ℝ → ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ y : ℝ, 4 ≤ y → ∀ v : ℝ, y ≤ v → v ≤ 2*y →
    ∀ x ∈ Icc (4:ℝ) (35/2), |q v x - q y x| ≤ M * log (v/y) ^ quarter

/-- The energy modulus supplied to the matched high-row feedback. -/
def LightQuarter (f : ℝ → ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ y : ℝ, 4 ≤ y → ∀ v : ℝ, y ≤ v → v ≤ 2*y →
    ∀ x ∈ Icc (4:ℝ) 18, |f v x - f y x| ≤ M * log (v/y) ^ quarter

theorem CoreQuarter.relative (he : CoreQuarter q M) (hM : 0 ≤ M)
    (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y) (hx : x ∈ Icc (4:ℝ) (35/2)) :
    |q v x - q y x| ≤ M * log (v/y) ^ eighth := by
  have hl := log_ratio_mem (by linarith : 0 < y) hv hv'
  exact (he y hy v hv hv' x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' hl.1 hl.2 (by norm_num [eighth])
      (by norm_num [eighth,quarter])) hM)

theorem Auxiliary.extended_modulus {a : ℝ} (h : Auxiliary q M) (hK : MaskBound K)
    (hΛ : 0 ≤ Λ) (hy : 4 ≤ y) (hv : y ≤ v)
    (hx : x ∈ Icc (4:ℝ) 18)
    (hq : |q v (corePoint x) - q y (corePoint x)| ≤ M * log (v/y) ^ a)
    (hs : |switch v - switch y| ≤ K * log (v/y) ^ a) :
    |extended q M Λ v x - extended q M Λ y x| ≤
      extensionCost K Λ * M * log (v/y) ^ a := by
  have hM := h.nonneg
  have hK₀ := zero_le_one.trans hK.one
  have hl := log_nonneg ((one_le_div (by linarith : 0 < y)).mpr hv)
  let X := taper x * cusp x + Λ * bump x
  have hp : |X| ≤ 1 + Λ := by
    have h₁ := taper_mem x
    have h₂ := cusp_mem hx
    have h₃ := bump_mem x
    rw [abs_of_nonneg (show 0 ≤ X from add_nonneg (mul_nonneg h₁.1 h₂.1)
      (mul_nonneg hΛ h₃.1))]
    exact add_le_add (mul_le_one₀ h₁.2 h₂.1 h₂.2) (mul_le_of_le_one_right hΛ h₃.2)
  have he : extended q M Λ v x - extended q M Λ y x =
      taper x * (q v (corePoint x) - q y (corePoint x)) + M * (switch v - switch y) * X := by
    rw [h.affine (hy.trans hv), h.affine hy]
    unfold X
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (taper_mem x).1, abs_of_nonneg hM]
  apply le_trans (add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) (taper_mem x).2).trans hq)
    (mul_le_mul (mul_le_mul_of_nonneg_left hs hM)
      hp (abs_nonneg _) (by positivity)))
  have hc : 1 + K*(1+Λ) ≤ extensionCost K Λ := by
    unfold extensionCost baseCost
    linarith
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM) (by positivity))

theorem Auxiliary.extended_relative (h : Auxiliary q M) (hK : MaskBound K)
    (hΛ : 0 ≤ Λ) (hy : 4 ≤ y) (hv : y ≤ v)
    (hx : x ∈ Icc (4:ℝ) 18) (hv' : v ≤ 2*y) :
    |extended q M Λ v x - extended q M Λ y x| ≤
      extensionCost K Λ * M * log (v/y) ^ eighth := by
  exact h.extended_modulus hK hΛ hy hv hx
    (h.relative y hy v hv hv' _ (corePoint_band x)) (hK.energy y hy v hv hv')

theorem Auxiliary.extended_quarter (h : Auxiliary q M) (hK : MaskBound K)
    (hΛ : 0 ≤ Λ) (he : CoreQuarter q M) :
    LightQuarter (extended q M Λ) (extensionCost K Λ * M) :=
  fun y hy v hv hv' x hx => h.extended_modulus hK hΛ hy hv hx
    (he y hy v hv hv' _ (corePoint_band x)) (hK.energyQuarter y hy v hv)

theorem Auxiliary.spatial (h : Auxiliary q M) (hK : MaskBound K) (hΛ : 0 ≤ Λ) :
    Spatial (extended q M Λ) (extensionCost K Λ * M) := by
  refine ⟨⟨(h.extended_slice hK hΛ (by norm_num : (4:ℝ) ≤ 4)).nonneg,
    fun _ hy => (h.extended_slice hK hΛ hy).continuous, ?_,
    fun _ hy => (h.extended_slice hK hΛ hy).size, ?_⟩,
    fun _ hy => (h.extended_slice hK hΛ hy).left,
    fun _ hy => (h.extended_slice hK hΛ hy).right,
    fun _ hy => (h.extended_slice hK hΛ hy).holder⟩
  · intro x _
    rw [extended, switch_low (by norm_num : (0:ℝ) < 4) (by norm_num [switchStart]), zero_mul]
  · intro y hy v hv hv' x hx
    exact h.extended_relative hK hΛ hy hv hx hv'

end Froissart.Rate
