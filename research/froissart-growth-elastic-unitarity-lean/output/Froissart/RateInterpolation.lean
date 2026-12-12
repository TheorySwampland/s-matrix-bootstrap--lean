module

public import Froissart.RateAnalytic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation in logarithmic energy

Use the allowed constant shift in the truncation to put the integer knots
at 6 + κ log y. Linear interpolation is continuous at each knot. On every
dyadic interval of positive energies at most one knot is crossed. The
physical degree and the complex estimates below use the same two terms.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- The lower of the two degrees at energy y. -/
def degree (y : ℝ) : ℕ := 6 + ⌊κ * log y⌋₊

/-- Affine interpolation parameter. Below threshold the input vanishes. -/
def fraction (y : ℝ) : ℝ := κ * log y - ⌊κ * log y⌋₊

/-- The absorption row before taking the energy Cauchy transform.
The argument w is the small root at the chosen complex transfer. -/
def profile (σ : ℝ → ℝ → ℝ) (w : ℂ) (y : ℝ) : ℂ :=
  complexRow (σ y) (degree y) (fraction y) w

def rowCost : ℝ := 14 / π * geometricCost * (21 / r 4) ^ 3

def transferCost (M : ℝ) : ℝ := 3 * rowCost * M

/-- The hypotheses use the raw density, including its variable energy weight.
Only the light interval is tested. The transfer variable x has no relation to
the real cap of the complex contour. -/
structure LightFamily (σ : ℝ → ℝ → ℝ) (ν M : ℝ) : Prop where
  exponent : ν ∈ Ioc (0 : ℝ) 1
  nonneg : 0 ≤ M
  continuous : ∀ y : ℝ, 0 < y → ContinuousOn (σ y) (Icc 4 18)
  low : ∀ y : ℝ, 0 < y → y < 4 → ∀ x ∈ Icc (4 : ℝ) 18, σ y x = 0
  size : ∀ y : ℝ, 1 ≤ y → ∀ x ∈ Icc (4 : ℝ) 18, |σ y x| ≤ M * y ^ p x
  relative : ∀ y : ℝ, 1 ≤ y → ∀ v : ℝ, y ≤ v → v ≤ 2 * y →
    ∀ x ∈ Icc (4 : ℝ) 18, |σ v x - σ y x| ≤ M * y ^ p x * log (v / y) ^ ν

variable {s y v ν M t : ℝ} {σ : ℝ → ℝ → ℝ} {z w : ℂ}

theorem rowCost_pos : 0 < rowCost := by
  have h₁ := geometricCost_pos
  have h₂ := r_pos 4
  unfold rowCost
  positivity

theorem transferCost_nonneg (hM : 0 ≤ M) : 0 ≤ transferCost M :=
  mul_nonneg (mul_nonneg (by norm_num) rowCost_pos.le) hM

theorem fraction_mem (hy : 1 ≤ y) : fraction y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by norm_num [κ]) (Real.log_nonneg hy))),
    sub_le_iff_le_add.mpr (by linarith [Nat.lt_floor_add_one (κ * log y)])⟩

theorem degree_fraction (y : ℝ) : (degree y : ℝ) + fraction y = 6 + κ * log y := by
  unfold degree fraction
  push_cast
  ring

theorem degree_cap (hy : 1 ≤ y) : (degree y : ℝ) + 1 ≤ κ * log y + 7 := by
  linarith only [(fraction_mem hy).1, degree_fraction y]

theorem degree_mono (hy : 0 < y) (hv : y ≤ v) : degree y ≤ degree v := by
  unfold degree
  exact Nat.add_le_add_left (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (Real.log_le_log hy hv) (by norm_num [κ]))) _

theorem degree_compact (hy : 0 < y) (hv : y ≤ s) : degree y + 1 ≤ degree s + 1 :=
  Nat.succ_le_succ (degree_mono hy hv)

theorem log_ratio_mem (hy : 0 < y) (hv : y ≤ v) (hv' : v ≤ 2 * y) :
    log (v / y) ∈ Icc (0 : ℝ) 1 := by
  have h₁ := (one_le_div hy).mpr hv
  have h₂ := (div_le_iff₀ hy).mpr hv'
  exact ⟨Real.log_nonneg h₁,
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₁)).trans (by linarith)⟩

theorem degree_step (hy : 1 ≤ y) (hv : y ≤ v) (hv' : v ≤ 2 * y) :
    degree v ≤ degree y + 1 := by
  have hy' := zero_lt_one.trans_le hy
  have hlog := (log_ratio_mem hy' hv hv').2
  rw [Real.log_div (hy'.trans_le hv).ne' hy'.ne'] at hlog
  have hgap : κ * log v - κ * log y ≤ 1 := by unfold κ; linarith
  have hθ : fraction y < 1 := by
    unfold fraction
    linarith [Nat.lt_floor_add_one (κ * log y)]
  have h : (degree v : ℝ) < degree y + 2 := by
    linarith only [hgap, hθ, (fraction_mem (hy.trans hv)).1, degree_fraction v, degree_fraction y]
  have h' : degree v < degree y + 2 := by exact_mod_cast h
  exact Nat.lt_succ_iff.mp h'

theorem profile_physical (σ : ℝ → ℝ → ℝ) (e : Bool) (y : ℝ) (ht : t < c-d) :
    profile σ (conformal e t) y = (row (σ y) (degree y) (fraction y) t : ℂ) :=
  complexRow_physical _ _ _ _ ht

theorem profile_low (h : LightFamily σ ν M) (w : ℂ) (hy : 0 < y) (hy' : y < 4) :
    profile σ w y = 0 := by
  have he : (∫ x in (4 : ℝ)..18, (σ y x : ℂ) * complexMix (degree y) (fraction y) x w) =
      ∫ _ in (4 : ℝ)..18, (0 : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (4 : ℝ) ≤ 18)] at hx
    dsimp only
    rw [h.low y hy hy' x hx, Complex.ofReal_zero, zero_mul]
  rw [profile, complexRow, he, intervalIntegral.integral_zero, mul_zero]

/-- Exact linearity in the density, retaining the same interpolation. -/
theorem complexRow_sub {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 4 18))
    (hg : ContinuousOn g (Icc 4 18)) (n : ℕ) (θ : ℝ) (hw : ‖w‖ ≤ r 2) :
    complexRow f n θ w - complexRow g n θ w = complexRow (fun x => f x - g x) n θ w := by
  unfold complexRow
  rw [← mul_sub, ← intervalIntegral.integral_sub (complexRow_integrable hf n θ hw)
    (complexRow_integrable hg n θ hw)]
  simp only [Complex.ofReal_sub, sub_mul]

theorem complexRow_next (f : ℝ → ℝ) (w : ℂ) (n : ℕ) :
    complexRow f n 1 w = complexRow f (n+1) 0 w := by
  simp [complexRow, complexMix]

/-- Within one degree cell, the weight difference multiplies the endpoint difference. -/
theorem complexRow_difference {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 4 18))
    (n : ℕ) (θ η : ℝ) (hw : ‖w‖ ≤ r 2) :
    complexRow f n η w - complexRow f n θ w =
      ((η-θ : ℝ) : ℂ) * (complexRow f (n+1) 0 w - complexRow f n 0 w) := by
  unfold complexRow
  rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub (complexRow_integrable hf n η hw)
    (complexRow_integrable hf n θ hw), ← intervalIntegral.integral_sub
    (complexRow_integrable hf (n+1) 0 hw) (complexRow_integrable hf n 0 hw),
    mul_left_comm ((η-θ : ℝ) : ℂ) ((1 / π : ℝ) : ℂ),
    ← intervalIntegral.integral_const_mul ((η-θ : ℝ) : ℂ)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [complexMix, Complex.ofReal_sub, Complex.ofReal_zero, Complex.ofReal_one]
  ring

/-- A uniform bound on endpoints of successive degree cells implies a
Lipschitz estimate even when the interval crosses a knot. -/
theorem neighboring_difference {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 4 18))
    (hw : ‖w‖ ≤ r 2) {n m : ℕ} {θ η U : ℝ}
    (hn : n ≤ m) (hm : m ≤ n + 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (horder : (n : ℝ) + θ ≤ m + η)
    (hbound : ∀ k : ℕ, n ≤ k → ‖complexRow f k 0 w‖ ≤ U) :
    dist (complexRow f m η w) (complexRow f n θ w) ≤ 2 * U * ((m + η) - (n + θ)) := by
  have hcell (k : ℕ) (hk : n ≤ k) (a b : ℝ) (hab : a ≤ b) :
      dist (complexRow f k b w) (complexRow f k a w) ≤ 2 * U * (b-a) := by
    rw [dist_eq_norm, complexRow_difference hf k a b hw, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    apply le_trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hbound (k+1) (hk.trans k.le_succ)) (hbound k hk))) (sub_nonneg.mpr hab))
    exact le_of_eq (by ring)
  rcases eq_or_lt_of_le hn with he | he
  · subst m
    simpa only [add_sub_add_left_eq_sub] using hcell n le_rfl θ η (by linarith)
  have he' := Nat.le_antisymm hm (Nat.succ_le_of_lt he)
  subst m
  calc
    _ ≤ dist (complexRow f (n+1) η w) (complexRow f (n+1) 0 w) +
        dist (complexRow f (n+1) 0 w) (complexRow f n θ w) := dist_triangle _ _ _
    _ ≤ 2*U*(η-0) + 2*U*(1-θ) := by
      refine add_le_add (hcell _ n.le_succ _ _ hη.1) ?_
      rw [← complexRow_next f w n]
      exact hcell n le_rfl _ _ hθ.2
    _ = _ := by push_cast; ring

theorem SmallRoot.norm_cap (hw : SmallRoot z w) (ht : t ∈ Icc 0 2)
    (hz : z.re ≤ t ∨ 2*c-t ≤ z.re) : ‖w‖ ≤ r 2 := by
  have htc : t < c-d := ht.2.trans_lt (by norm_num [c,d])
  exact (hw.cap_bound htc hz).trans
    (r_strictMono.monotoneOn htc (by norm_num [c,d]) ht.2)

/-- A single exponent bound also holds for all degrees larger than the active one. -/
theorem row_above_degree {f : ℝ → ℝ} (hw : SmallRoot z w) (ht : t ∈ Icc 0 2)
    (hz : z.re ≤ t ∨ 2*c-t ≤ z.re) (hy : 0 < y) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Icc (4 : ℝ) 18, |f x| ≤ M * y ^ p x)
    {k : ℕ} (hk : degree y ≤ k) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖complexRow f k θ w‖ ≤ rowCost * M * y ^ p t / (1 + ‖z‖) ^ 3 := by
  have hk' : (degree y : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hn : ((3:ℕ) : ℝ) + κ * log y ≤ k + 1 := by
    unfold degree at hk'
    push_cast at hk' ⊢
    linarith only [hk', Nat.lt_floor_add_one (κ * log y)]
  have hm : 3 ≤ k + 1 := by
    unfold degree at hk
    omega
  exact complexRow_bound hw ht hz hy hM hf hθ hm hn

theorem profile_size (h : LightFamily σ ν M) (hw : SmallRoot z w) (ht : t ∈ Icc 0 2)
    (hz : z.re ≤ t ∨ 2*c-t ≤ z.re) (hy : 0 < y) :
    ‖profile σ w y‖ ≤ transferCost M * y ^ p t / (1 + ‖z‖) ^ 3 := by
  have hK := transferCost_nonneg h.nonneg
  by_cases hy' : 1 ≤ y
  · apply le_trans (row_above_degree hw ht hz hy h.nonneg (h.size y hy') le_rfl
      (fraction_mem hy'))
    have hmul : rowCost * M ≤ transferCost M := by
      unfold transferCost
      linarith only [mul_nonneg rowCost_pos.le h.nonneg]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (by positivity))
      (by positivity)
  rw [profile_low h w hy (by linarith), norm_zero]
  positivity

/-- The same cap gives both the direct and the reflected transfer estimate.
The exponent here may in particular be chosen to be 1 − p(τ). -/
theorem profile_relative (h : LightFamily σ ν M) (hw : SmallRoot z w) (ht : t ∈ Icc 0 2)
    (hz : z.re ≤ t ∨ 2*c-t ≤ z.re) (hy : 0 < y) (hv : y ≤ v) (hv' : v ≤ 2*y) :
    dist (profile σ w v) (profile σ w y) ≤
      transferCost M * y ^ p t / (1 + ‖z‖) ^ 3 * log (v / y) ^ ν := by
  have hv₀ := hy.trans_le hv
  have hlog := log_ratio_mem hy hv hv'
  have hln : 0 ≤ log (v / y) := hlog.1
  have hM := h.nonneg
  have hK := transferCost_nonneg hM
  by_cases hy₁ : 1 ≤ y
  case neg =>
    rw [profile_low h w hy (by linarith), profile_low h w hv₀ (by linarith), dist_self]
    positivity
  have hwt := hw.norm_cap ht hz
  have hθ := fraction_mem hy₁
  have hη := fraction_mem (hy₁.trans hv)
  have hdeg := degree_mono hy hv
  have horder : (degree y : ℝ) + fraction y ≤ degree v + fraction v := by
    rw [degree_fraction, degree_fraction]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log hy hv)
      (by norm_num [κ]))
  let U := rowCost * M * y ^ p t / (1 + ‖z‖) ^ 3
  have hU : 0 ≤ U := by
    have := rowCost_pos
    unfold U
    positivity
  have hbound (k : ℕ) (hk : degree y ≤ k) : ‖complexRow (σ y) k 0 w‖ ≤ U :=
    row_above_degree hw ht hz hy hM (h.size y hy₁) hk (by norm_num)
  let a := complexRow (σ y) (degree v) (fraction v) w
  have h₁ : dist (profile σ w v) a ≤ U * log (v / y) ^ ν := by
    rw [dist_eq_norm, profile, show a = complexRow (σ y) (degree v) (fraction v) w from rfl,
      complexRow_sub (h.continuous v hv₀) (h.continuous y hy) _ _ hwt]
    have hf : ∀ x ∈ Icc (4 : ℝ) 18,
        |σ v x - σ y x| ≤ M * log (v / y) ^ ν * y ^ p x := by
      intro x hx
      exact (h.relative y hy₁ v hv hv' x hx).trans_eq (by ring)
    apply le_trans (row_above_degree (f := fun x => σ v x - σ y x)
      hw ht hz hy (by positivity) hf hdeg hη)
    unfold U
    exact le_of_eq (by ring)
  have h₂ : dist a (profile σ w y) ≤ 2 * U * log (v / y) ^ ν := by
    apply le_trans (neighboring_difference (h.continuous y hy) hwt hdeg
      (degree_step hy₁ hv hv') hθ hη horder hbound)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [degree_fraction, degree_fraction]
    apply le_trans _ (Real.self_le_rpow_of_le_one hln hlog.2 h.exponent.2)
    rw [Real.log_div hv₀.ne' hy.ne'] at hln ⊢
    unfold κ
    linarith
  apply le_trans ((dist_triangle _ a _).trans (add_le_add h₁ h₂))
  unfold U transferCost
  exact le_of_eq (by ring)

end Froissart.Rate
