module

public import Froissart.RateGlobal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed cut-off and a separated positive buffer

All changes of the real density take place on the light band. Both endpoints
are included in every seminorm. The energy transition acts on the whole
extension and is exactly one wherever the auxiliary kernel can be nonzero.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy

namespace Froissart.Rate

abbrev eighth : ℝ := 1 / 8

abbrev quarter : ℝ := 1 / 4

/-- Spatial data on the closed light interval. -/
structure Slice (g : ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  left : g 4 = 0
  right : g 18 = 0
  size : ∀ x ∈ Icc (4 : ℝ) 18, |g x| ≤ C
  holder : ∀ x ∈ Icc (4 : ℝ) 18, ∀ x' ∈ Icc (4 : ℝ) 18,
    |g x - g x'| ≤ C * |x-x'| ^ eighth

variable {g h : ℝ → ℝ} {a b x u C D K : ℝ}

theorem Slice.continuous (hg : Slice g C) : ContinuousOn g (Icc 4 18) := by
  have ht : HolderOnWith ⟨C, hg.nonneg⟩ ⟨eighth, by norm_num [eighth]⟩ g (Icc 4 18) :=
    holder_of_dist_le (fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq]
      exact hg.holder x hx y hy)
  exact ht.continuousOn (by change (0:ℝ) < eighth; norm_num [eighth])

theorem Slice.clamp (hg : Slice g C) (x : ℝ) :
    light g x = (g (projIcc 4 18 (by norm_num) x) : ℂ) := by
  rcases lt_or_ge x 4 with h₀ | h₀
  · have hn : x ∉ Icc (4 : ℝ) 18 := fun h => h₀.not_ge h.1
    simp [light, hn, projIcc_of_le_left (by norm_num : (4:ℝ) ≤ 18) h₀.le, hg.left]
  rcases le_or_gt x 18 with hh | hh
  · have hx : x ∈ Icc (4 : ℝ) 18 := ⟨h₀,hh⟩
    simp [light, hx, projIcc_of_mem (by norm_num : (4 : ℝ) ≤ 18) hx]
  · have hn : x ∉ Icc (4 : ℝ) 18 := fun h => hh.not_ge h.2
    simp [light, hn, projIcc_of_right_le (by norm_num : (4:ℝ) ≤ 18) hh.le, hg.right]

theorem Slice.regular (hg : Slice g C) : Regular (light g) eighth C := by
  refine ⟨by norm_num [eighth], by norm_num [eighth], hg.nonneg, integrable_light hg.continuous, ?_⟩
  intro x y
  let P := projIcc (4 : ℝ) 18 (by norm_num)
  rw [hg.clamp x, hg.clamp y, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Real.dist_eq]
  apply (hg.holder _ (P x).property _ (P y).property).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
    (Set.abs_projIcc_sub_projIcc (by norm_num)) (by norm_num [eighth])) hg.nonneg

theorem Slice.mono (hg : Slice g C) (hCD : C ≤ D) : Slice g D :=
  ⟨hg.nonneg.trans hCD, hg.left, hg.right, fun x hx => (hg.size x hx).trans hCD,
    fun x hx y hy => (hg.holder x hx y hy).trans (mul_le_mul_of_nonneg_right hCD (by positivity))⟩

theorem Slice.add (hg : Slice g C) (hh : Slice h D) : Slice (fun x => g x + h x) (C + D) := by
  refine ⟨add_nonneg hg.nonneg hh.nonneg, by simp [hg.left,hh.left],
    by simp [hg.right,hh.right], ?_, ?_⟩
  · intro x hx
    exact (abs_add_le _ _).trans (add_le_add (hg.size x hx) (hh.size x hx))
  intro x hx y hy
  rw [show g x + h x - (g y + h y) = (g x - g y) + (h x - h y) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hg.holder x hx y hy) (hh.holder x hx y hy))

theorem Slice.scale (hg : Slice g C) (ha : 0 ≤ a) : Slice (fun x => a * g x) (a * C) := by
  refine ⟨mul_nonneg ha hg.nonneg, by simp [hg.left], by simp [hg.right], ?_, ?_⟩
  · intro x hx
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hg.size _ hx) ha
  intro x hx y hy
  rw [← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.holder x hx y hy) ha

/-- Smooth transition on an ordinary real interval. -/
def gate (a b x : ℝ) : ℝ := smoothTransition ((x-a)/(b-a))

theorem gate_mem (a b x : ℝ) : gate a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem gate_left (hab : a < b) (hx : x ≤ a) : gate a b x = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))

theorem gate_right (hab : a < b) (hx : b ≤ x) : gate a b x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))

theorem gate_holder (hab : a < b) {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : ℝ, |gate a b x - gate a b y| ≤ K * |x-y| ^ α := by
  obtain ⟨L,hL⟩ := (show ContDiff ℝ 1 Real.smoothTransition from
    Real.smoothTransition.contDiff).contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_Icc (0 : ℝ) 1) isCompact_Icc
  have hba := sub_pos.mpr hab
  refine ⟨max 1 ((L:ℝ)/(b-a)), le_max_left _ _, ?_⟩
  intro x y
  rcases le_total |x-y| 1 with h | h
  · let P := projIcc (0 : ℝ) 1 zero_le_one
    have hl := hL.dist_le_mul _ (P ((x-a)/(b-a))).property _ (P ((y-a)/(b-a))).property
    simp only [P, Real.smoothTransition.projIcc, Real.dist_eq] at hl
    unfold gate
    apply hl.trans
    have hp := mul_le_mul_of_nonneg_left
      (Set.abs_projIcc_sub_projIcc (c := (x-a)/(b-a)) (d := (y-a)/(b-a)) zero_le_one) L.coe_nonneg
    apply hp.trans
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hba,
      show (L:ℝ) * (|x-y|/(b-a)) = (L:ℝ)/(b-a) * |x-y| by ring]
    exact mul_le_mul (le_max_right _ _) (Real.self_le_rpow_of_le_one (abs_nonneg _) h hα.2)
      (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  · have hx := gate_mem a b x
    have hy := gate_mem a b y
    have he : |gate a b x - gate a b y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    exact he.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow h hα.1))

/-- The switch starts strictly above Y = 144/7 and is flat at the support floor. -/
def switchStart : ℝ := (144 / 7 + 560 / 27) / 2

def switch (y : ℝ) : ℝ := gate (log switchStart) (log (560/27)) (log y)

def taper (x : ℝ) : ℝ := 1 - gate (35/2) (141/8) x

/-- The buffer has a plateau of length 1/8 separated from the core by 5/8. -/
def bump (x : ℝ) : ℝ := gate (282/16) (283/16) x * (1 - gate (285/16) (286/16) x)

/-- The onset above 17 is continuous even at the first point of the extension. -/
def cusp (x : ℝ) : ℝ := (max x 17 - 17) ^ eighth

theorem switch_mem (y : ℝ) : switch y ∈ Icc (0 : ℝ) 1 := gate_mem _ _ _

theorem switch_gap : log switchStart < log (560/27) :=
  Real.log_lt_log (by norm_num [switchStart]) (by norm_num [switchStart])

theorem switch_low (hx : 0 < x) (hx' : x ≤ switchStart) : switch x = 0 :=
  gate_left switch_gap (Real.log_le_log hx hx')

theorem switch_high (hx : 560/27 ≤ x) : switch x = 1 :=
  gate_right switch_gap (Real.log_le_log (by norm_num) hx)

theorem taper_mem (x : ℝ) : taper x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (gate_mem _ _ _).2, sub_le_self _ (gate_mem _ _ _).1⟩

theorem taper_one (hx : x ≤ 35/2) : taper x = 1 := by
  rw [taper, gate_left (by norm_num : (35:ℝ)/2 < 141/8) hx, sub_zero]

theorem taper_zero (hx : 141/8 ≤ x) : taper x = 0 := by
  rw [taper, gate_right (by norm_num : (35:ℝ)/2 < 141/8) hx, sub_self]

theorem bump_mem (x : ℝ) : bump x ∈ Icc (0 : ℝ) 1 := by
  have h₁ := gate_mem (282/16) (283/16) x
  have h₂ := gate_mem (285/16) (286/16) x
  exact ⟨mul_nonneg h₁.1 (sub_nonneg.mpr h₂.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr h₂.2) h₁.2).trans (sub_le_self _ h₂.1)⟩

theorem bump_left (hx : x ≤ 282/16) : bump x = 0 := by
  rw [bump, gate_left (by norm_num : (282:ℝ)/16 < 283/16) hx, zero_mul]

theorem bump_right (hx : 286/16 ≤ x) : bump x = 0 := by
  rw [bump, gate_right (by norm_num : (285:ℝ)/16 < 286/16) hx, sub_self, mul_zero]

theorem bump_plateau (hx : x ∈ Icc (283/16 : ℝ) (285/16)) : bump x = 1 := by
  rw [bump, gate_right (by norm_num : (282:ℝ)/16 < 283/16) hx.1,
    gate_left (by norm_num : (285:ℝ)/16 < 286/16) hx.2]
  norm_num

theorem cusp_mem (hx : x ∈ Icc (4 : ℝ) 18) : cusp x ∈ Icc (0 : ℝ) 1 := by
  have h := sub_nonneg.mpr (le_max_right x (17 : ℝ))
  exact ⟨Real.rpow_nonneg h _, Real.rpow_le_one h
    (by linarith [max_le hx.2 (by norm_num : (17 : ℝ) ≤ 18)]) (by norm_num [eighth])⟩

theorem cusp_zero (hx : x ≤ 17) : cusp x = 0 := by
  rw [cusp, max_eq_right hx, sub_self, Real.zero_rpow (by norm_num [eighth])]

theorem cusp_holder (x y : ℝ) : |cusp x - cusp y| ≤ |x-y| ^ eighth := by
  have h (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : u ^ eighth - v ^ eighth ≤ |u-v| ^ eighth := by
    rw [sub_le_iff_le_add]
    apply le_trans (Real.rpow_le_rpow hu (sub_le_iff_le_add.mp (le_abs_self (u-v)))
      (by norm_num [eighth] : 0 ≤ eighth))
    exact Real.rpow_add_le_add_rpow (abs_nonneg _) hv (by norm_num [eighth]) (by norm_num [eighth])
  have h' (a b : ℝ) : cusp a - cusp b ≤ |a-b| ^ eighth := by
    apply le_trans (h _ _ (sub_nonneg.mpr (le_max_right a 17))
      (sub_nonneg.mpr (le_max_right b 17)))
    rw [sub_sub_sub_cancel_right]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _) (by norm_num [eighth])
  rw [abs_le]
  have hh := h' y x
  rw [abs_sub_comm y x] at hh
  exact ⟨by linarith, h' x y⟩

/-- A common fixed norm coefficient, independent of the input and coupling. -/
structure MaskBound (K : ℝ) : Prop where
  one : 1 ≤ K
  energyQuarter : ∀ y : ℝ, 4 ≤ y → ∀ v : ℝ, y ≤ v →
    |switch v - switch y| ≤ K * log (v/y) ^ quarter
  taper : ∀ x x' : ℝ,
    |Rate.taper x - Rate.taper x'| ≤ K * |x-x'| ^ eighth
  bump : Slice Rate.bump K

theorem MaskBound.energy (hK : MaskBound K) (y : ℝ) (hy : 4 ≤ y) (v : ℝ)
    (hv : y ≤ v) (hv' : v ≤ 2*y) : |switch v - switch y| ≤ K * log (v/y) ^ eighth := by
  have hl := log_ratio_mem (by linarith : 0 < y) hv hv'
  apply (hK.energyQuarter y hy v hv).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' hl.1 hl.2 (by norm_num [eighth])
      (by norm_num [eighth,quarter])) (zero_le_one.trans hK.one)

theorem exists_maskBound : ∃ K : ℝ, MaskBound K := by
  have hε : eighth ∈ Icc (0:ℝ) 1 := by norm_num [eighth]
  obtain ⟨A,hA,ha⟩ := gate_holder switch_gap (by norm_num [quarter] : quarter ∈ Icc (0:ℝ) 1)
  obtain ⟨B,hB,hb⟩ := gate_holder (by norm_num : (35:ℝ)/2 < 141/8) hε
  obtain ⟨L,hL,hl⟩ := gate_holder (by norm_num : (282:ℝ)/16 < 283/16) hε
  obtain ⟨R,hR,hr⟩ := gate_holder (by norm_num : (285:ℝ)/16 < 286/16) hε
  refine ⟨A+B+L+R, ⟨by linarith, ?_, ?_, ⟨by linarith,
    bump_left (by norm_num), bump_right (by norm_num), ?_, ?_⟩⟩⟩
  · intro y hy v hv
    have hy' : 0 < y := by linarith
    have hlog := Real.log_nonneg ((one_le_div hy').mpr hv)
    have h := ha (log v) (log y)
    rw [← Real.log_div (hy'.trans_le hv).ne' hy'.ne', abs_of_nonneg hlog] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro x y
    rw [Rate.taper, Rate.taper, sub_sub_sub_cancel_left, abs_sub_comm]
    exact (hb x y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro x _
    rw [abs_of_nonneg (bump_mem x).1]
    exact (bump_mem x).2.trans (by linarith)
  intro x _ y _
  let l := gate (282/16) (283/16)
  let r := gate (285/16) (286/16)
  have he : bump x - bump y = (l x - l y) * (1 - r x) + l y * (r y - r x) := by
    unfold bump l r
    ring
  have hl' : |l y| ≤ 1 := by
    rw [abs_of_nonneg (gate_mem _ _ _).1]
    exact (gate_mem _ _ _).2
  have hr' : |1 - r x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (gate_mem _ _ _).2)]
    exact sub_le_self _ (gate_mem _ _ _).1
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_sub_comm (r y)]
  apply le_trans (add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) hr').trans (hl x y))
    ((mul_le_of_le_one_left (abs_nonneg _) hl').trans (hr x y)))
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Froissart.Rate
