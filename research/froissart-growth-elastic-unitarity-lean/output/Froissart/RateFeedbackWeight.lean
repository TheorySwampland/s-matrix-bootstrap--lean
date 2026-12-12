module

public import Froissart.RatePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The matched-density estimate for the stronger energy modulus

For y ≤ v ≤ 2y use one common integer degree. Each active degree of either
row has an offset in [4,8] at both energies. A quarter-power modulus in log
energy and an eighth-power modulus in space give the sixteenth-power spatial
estimate for the energy difference. The resulting bank difference costs only
an eighth power of the log increment.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy
open scoped Interval

namespace Froissart.Rate

def stripped (f : ℝ → ℝ → ℝ) (y : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  phaseWeight (offset y n) x * f y x

def changeCost : ℝ := (9 * factor chartOrder + 126 + 28 * extraCost) * phaseCap

variable {f : ℝ → ℝ → ℝ} {M u x y v δ δ' t : ℝ} {n : ℕ}

theorem offset_pair (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (hn : degree y ≤ n) (hn' : n ≤ degree v + 1) :
    offset y n ∈ Icc (4:ℝ) 8 ∧ offset v n ∈ Icc (4:ℝ) 8 := by
  have hy' : 0 < y := by linarith
  have hl := log_ratio_mem hy' hv hv'
  rw [Real.log_div (hy'.trans_le hv).ne' hy'.ne'] at hl
  have h₁ : (degree y : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h₂ : (n:ℝ) ≤ degree v + 1 := by exact_mod_cast hn'
  have h₃ := (fraction_mem (by linarith : 1 ≤ y)).2
  have h₄ := degree_cap (by linarith : 1 ≤ v)
  have h₅ := degree_fraction y
  unfold offset κ
  unfold κ at h₄ h₅
  exact ⟨⟨by linarith [hl.1,hl.2], by linarith [hl.1,hl.2]⟩,
    ⟨by linarith [hl.1,hl.2], by linarith [hl.1,hl.2]⟩⟩

theorem phaseWeight_offset (hx : x ∈ Icc (4:ℝ) 18)
    (hδ : δ ∈ Icc (4:ℝ) 8) (hδ' : δ' ∈ Icc (4:ℝ) 8) :
    |phaseWeight δ x - phaseWeight δ' x| ≤ 6 * phaseCap * |δ-δ'| := by
  let a := log ((r x)⁻¹)
  have hi := (one_lt_inv₀ (r_pos _)).mpr (r_lt_one (light_support hx).2)
  have ha : 0 ≤ a := log_nonneg hi.le
  have ha' : a ≤ 6 := by
    have h₀ : r 0 ≤ r x := r_strictMono.monotoneOn (by norm_num [c,d])
      (light_support hx).2 (by linarith [hx.1])
    have h := Real.log_le_log (inv_pos.mpr (r_pos x)) (inv_anti₀ (r_pos 0) h₀)
    have hP := P₀_lt
    unfold P₀ q₀ κ at hP
    rw [one_div (r 0)] at hP
    exact h.trans (by linarith)
  let G := fun s => exp (a*s)
  let G' := fun s => G s * a
  have he (s : ℝ) : phaseWeight s x = G s :=
    Real.rpow_def_of_pos (inv_pos.mpr (r_pos x)) _
  have hd : ∀ s ∈ Icc (4:ℝ) 8, HasDerivWithinAt G (G' s) (Icc 4 8) s := by
    intro s _
    have h := ((hasDerivAt_id' s).const_mul a).exp
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  have hb : ∀ s ∈ Icc (4:ℝ) 8, ‖G' s‖ ≤ 6 * phaseCap := by
    intro s hs
    have hp := phaseWeight_mem hs hx
    unfold G'
    rw [← he, Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hp.1) ha), mul_comm]
    exact mul_le_mul ha' hp.2 (zero_le_one.trans hp.1) (by norm_num)
  rw [he,he]
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (4:ℝ) 8).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hδ' hδ

theorem phaseWeight_change (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (hn : degree y ≤ n) (hn' : n ≤ degree v + 1) (hx : x ∈ Icc (4:ℝ) 18) :
    |phaseWeight (offset v n) x - phaseWeight (offset y n) x| ≤
      phaseCap * log (v/y) ^ quarter := by
  have hy' : 0 < y := by linarith
  have hl := log_ratio_mem hy' hv hv'
  have hW := phaseCap_pos
  obtain ⟨ha,hb⟩ := offset_pair hy hv hv' hn hn'
  have he : offset y n - offset v n = κ * log (v/y) := by
    rw [offset, offset, Real.log_div (hy'.trans_le hv).ne' hy'.ne']
    ring
  rw [abs_sub_comm]
  apply (phaseWeight_offset hx ha hb).trans
  rw [he, abs_of_nonneg (mul_nonneg (by norm_num [κ]) hl.1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hl.1 hl.2
    (by norm_num [quarter] : quarter ≤ 1)) hW.le)
  unfold κ
  linarith only [mul_nonneg hW.le hl.1]

theorem Spatial.strip_slice (h : Spatial f M) (hy : 4 ≤ y)
    (hn : offset y n ∈ Icc (4:ℝ) 8) :
    Slice (stripped f y n) (9 * phaseCap * M) := by
  have hs : Slice (f y) M :=
    ⟨h.nonneg,h.left _ hy,h.right _ hy,h.size _ hy,h.holder _ hy⟩
  exact hs.strip hn

theorem Spatial.strip_change (h : Spatial f M) (he : LightQuarter f M)
    (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (hn : degree y ≤ n) (hn' : n ≤ degree v + 1) (hx : x ∈ Icc (4:ℝ) 18) :
    |stripped f v n x - stripped f y n x| ≤ 2 * phaseCap * M * log (v/y) ^ quarter := by
  have hM := h.nonneg
  have hW := phaseCap_pos
  have hl := (log_ratio_mem (by linarith : 0 < y) hv hv').1
  have hp := phaseWeight_mem (offset_pair hy hv hv' hn hn').2 hx
  have hh : stripped f v n x - stripped f y n x =
      phaseWeight (offset v n) x * (f v x - f y x) +
      (phaseWeight (offset v n) x - phaseWeight (offset y n) x) * f y x := by
    unfold stripped
    ring
  rw [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hp.1)]
  exact (add_le_add (mul_le_mul hp.2 (he y hy v hv hv' x hx) (abs_nonneg _) hW.le)
    (mul_le_mul (phaseWeight_change hy hv hv' hn hn' hx) (h.size _ hy x hx)
      (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem strip_interpolate {a b r B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (h₁ : r ≤ B * a ^ quarter) (h₂ : r ≤ B * b ^ eighth) :
    r ≤ B * a ^ eighth * b ^ chartOrder := by
  have ha' := Real.rpow_nonneg ha eighth
  have hb' := Real.rpow_nonneg hb chartOrder
  rw [show quarter = eighth + eighth by norm_num [quarter,eighth],
    Real.rpow_add' ha (by norm_num [eighth])] at h₁
  rw [show eighth = chartOrder + chartOrder by norm_num [eighth,chartOrder],
    Real.rpow_add' hb (by norm_num [chartOrder])] at h₂
  rw [mul_assoc]
  rcases le_total (a ^ eighth) (b ^ chartOrder) with h|h
  · exact h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ha') hB)
  · exact h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hb') hB)

theorem Spatial.strip_regular_difference (h : Spatial f M) (he : LightQuarter f M)
    (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (hn : degree y ≤ n) (hn' : n ≤ degree v + 1) :
    Regular (light (stripped f v n) - light (stripped f y n))
      chartOrder (18 * phaseCap * M * log (v/y) ^ eighth) := by
  have hM := h.nonneg
  have hW := phaseCap_pos
  have hl := (log_ratio_mem (by linarith : 0 < y) hv hv').1
  obtain ⟨ha,hb⟩ := offset_pair hy hv hv' hn hn'
  have h₁ := h.strip_slice hy ha
  have h₂ := h.strip_slice (hy.trans hv) hb
  have hs (x : ℝ) :
      ‖(light (stripped f v n) - light (stripped f y n)) x‖ ≤
        2 * phaseCap * M * log (v/y) ^ quarter := by
    rw [Pi.sub_apply, h₂.clamp, h₁.clamp, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact h.strip_change he hy hv hv' hn hn' (projIcc 4 18 (by norm_num) x).property
  refine ⟨by norm_num [chartOrder], by norm_num [chartOrder], by positivity,
    h₂.regular.integral.sub h₁.regular.integral, ?_⟩
  intro x x'
  apply strip_interpolate hl dist_nonneg (by positivity)
  · apply (dist_le_norm_add_norm _ _).trans
    apply (add_le_add (hs x) (hs x')).trans
    linarith only [show 0 ≤ phaseCap * M * log (v/y) ^ quarter by positivity]
  simp only [Pi.sub_apply]
  apply (dist_sub_sub_le _ _ _ _).trans
  exact (add_le_add (h₂.regular.holder x x') (h₁.regular.holder x x')).trans_eq (by ring)

theorem Slice.regular_sixteenth {g : ℝ → ℝ} (hg : Slice g M) :
    Regular (light g) chartOrder (2*M) := by
  have hM := hg.nonneg
  refine ⟨by norm_num [chartOrder], by norm_num [chartOrder], by positivity,
    hg.regular.integral, ?_⟩
  intro x u
  rcases le_total (dist x u) 1 with hd | hd
  · apply (hg.regular.holder x u).trans
    exact mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd (by norm_num [chartOrder])
        (by norm_num [chartOrder,eighth])) (by positivity) (by positivity)
  have hs (a : ℝ) : ‖light g a‖ ≤ M := by
    rw [hg.clamp, Complex.norm_real, Real.norm_eq_abs]
    exact hg.size _ (projIcc 4 18 (by norm_num) a).property
  apply (dist_le_norm_add_norm _ _).trans
  apply (add_le_add (hs x) (hs u)).trans
  rw [← two_mul]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd (by norm_num [chartOrder]))

theorem extraIntegral_difference {g g' : ℝ → ℝ} {C : ℝ}
    (hg : ContinuousOn g (Icc 4 18)) (hg' : ContinuousOn g' (Icc 4 18))
    (hC : 0 ≤ C) (h : ∀ x ∈ Icc (4:ℝ) 18, |g x - g' x| ≤ C) (ht : t ≤ 18) (n : ℕ) :
    |extraIntegral g n t - extraIntegral g' n t| ≤ 14 * C * extraCost := by
  have hc := phaseExtra_continuous ht n
  have hb (x : ℝ) (hx : x ∈ Ι (4:ℝ) 18) :
      ‖g x * phaseExtra n t x - g' x * phaseExtra n t x‖ ≤ C * extraCost := by
    rw [uIoc_of_le (by norm_num : (4:ℝ) ≤ 18)] at hx
    have hx' := Ioc_subset_Icc_self hx
    have hp := phaseExtra_mem ht hx' n
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hp.1]
    exact mul_le_mul (h _ hx') hp.2 hp.1 hC
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h₁ : IntervalIntegrable (fun x => g x * phaseExtra n t x) volume 4 18 :=
    (hg.mul hc).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable (fun x => g' x * phaseExtra n t x) volume 4 18 :=
    (hg'.mul hc).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_sub h₁ h₂,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 18-4)] at hi
  exact hi.trans_eq (by ring)

/-- The two terms use the same degree. Only the density and its degree offset change. -/
theorem Spatial.response_energy (h : Spatial f M) (he : LightQuarter f M)
    (hy : 4 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2*y)
    (hn : degree y ≤ n) (hn' : n ≤ degree v + 1) (ht : t ≤ 18) :
    dist (response (stripped f v n) n t) (response (stripped f y n) n t) ≤
      changeCost * M * log (v/y) ^ eighth := by
  have hM := h.nonneg
  have hW := phaseCap_pos
  have hl := log_ratio_mem (by linarith : 0 < y) hv hv'
  have hl₀ := hl.1
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hl.1 hl.2
    (by norm_num [eighth] : 0 ≤ eighth) (by norm_num [quarter,eighth] : eighth ≤ quarter)
  obtain ⟨ha,hb⟩ := offset_pair hy hv hv' hn hn'
  have h₁ := h.strip_slice hy ha
  have h₂ := h.strip_slice (hy.trans hv) hb
  have hd := h.strip_regular_difference he hy hv hv' hn hn'
  have hb (x : ℝ) (hx : x ∈ Icc (4:ℝ) 18) : |stripped f v n x - stripped f y n x| ≤
      2 * phaseCap * M * log (v/y) ^ eighth :=
    (h.strip_change he hy hv hv' hn hn' hx).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hbank := bank_fixed_bound (B := phaseCap * M * log (v/y) ^ eighth)
    hd (le_of_eq (by ring)) (fun x hx => by simp [light,hx])
    (fun x hx => by
      simp only [Pi.sub_apply, light, indicator_of_mem hx]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      apply (hb x hx).trans
      linarith only [show 0 ≤ phaseCap * M * log (v/y) ^ eighth by positivity]) true t
  have hlin := hd.bank_add h₁.regular_sixteenth true t
  rw [sub_add_cancel] at hlin
  have hex := extraIntegral_difference h₂.continuous h₁.continuous (by positivity) hb ht n
  unfold response
  apply (dist_add_add_le _ _ _ _).trans
  rw [dist_eq_norm, sub_eq_iff_eq_add.mpr hlin, dist_eq_norm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add hbank hex).trans_eq (by unfold changeCost; ring)

end Froissart.Rate
