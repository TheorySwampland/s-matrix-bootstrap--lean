module

public import Froissart.RateMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed contour for every spin

The contour endpoints `τ = 1.05` and `b' = 4.15` leave room both in the
power of the energy and in the exponential angular decay. In particular the
absorptive projection can carry an extra `A √(s log s)` degrees, with no upper
bound on the external spin. This variant avoids selecting a minimizer in `U`.
-/

@[expose] public section

noncomputable section

open Real Filter Set

namespace Froissart.Rate

/-- A single ellipse for the upper estimate. -/
def τ : ℝ := 21 / 20

/-- Slight increase of the right endpoint of the light strip in a lower bound for Q. -/
def b' : ℝ := 83 / 20

/-- Ellipse parameter for energy `s > 4` and transfer `t ≥ 0`. -/
def α (s t : ℝ) : ℝ := arcosh (1 + 2 * t / (s - 4))

theorem τ_mem : τ ∈ Icc (0 : ℝ) 2 := by norm_num [τ]

theorem b_lt_b' : b < b' := by norm_num [b, b']

theorem φ_τ_lt : φ τ < τ / 18 := by
  have h : τ < c - d := by norm_num [τ, c, d]
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope φ (fun t => 1 / D t)
    (by norm_num [τ] : 0 < τ) (continuousOn_φ h)
    (fun _ hx => hasDerivAt_φ (hx.2.trans h))
  have hd : 18 < D z := by
    apply lt_sqrt_of_sq_lt
    have hz' := hz.2
    unfold τ at hz'
    unfold c d
    nlinarith [sq_nonneg (21 / 20 - z)]
  rw [φ_zero, sub_zero, sub_zero] at he
  rw [← (eq_div_iff (by norm_num [τ] : τ ≠ 0)).mp he, one_div, inv_mul_eq_div]
  exact div_lt_div_of_pos_left (by norm_num [τ]) (by norm_num) hd

/-- The crude lower power `-κ φ(b)` suffices at this fixed contour. -/
theorem fixed_gap : 2 * (p τ - 1) + 1 / 1000 < -κ * φ b := by
  have h₁ := φ_τ_lt
  have h₂ := (φ_bounds (t := b) ⟨by norm_num [b], le_rfl⟩).2
  unfold p q₀ κ
  unfold τ at h₁ ⊢
  unfold b at h₂ ⊢
  linarith

theorem α_nonneg {s t : ℝ} (hs : 4 < s) (ht : 0 ≤ t) : 0 ≤ α s t :=
  arcosh_nonneg (le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr hs.le)))

theorem cosh_α {s t : ℝ} (hs : 4 < s) (ht : 0 ≤ t) : cosh (α s t) = 1 + 2 * t / (s - 4) :=
  cosh_arcosh (le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr hs.le)))

/-- Exact comparison, without a large-energy expansion or a bound on the spin. -/
theorem α_double {s : ℝ} (hs : 4 < s) : α s b' ≤ 2 * α s τ := by
  have ht : 0 ≤ τ := τ_mem.1
  have hb : 0 ≤ b' := by norm_num [b']
  have ha := α_nonneg hs ht
  apply Real.cosh_strictMonoOn.le_iff_le (α_nonneg hs hb)
    (show 0 ≤ 2 * α s τ by positivity) |>.mp
  rw [cosh_α hs hb, cosh_two_mul, Real.sinh_sq, cosh_α hs ht]
  have hq : 2 * b' / (s - 4) ≤ 4 * (2 * τ / (s - 4)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num [b', τ]) (by linarith)
  nlinarith [sq_nonneg (2 * τ / (s - 4))]

/-- A bound sufficient to absorb the spin cutoff of the positive polynomial factor. -/
theorem α_sqrt_le {s : ℝ} (hs : 16 ≤ s) : √s * α s b' ≤ 6 := by
  have hs' : 4 < s := by linarith
  have hs₀ : 0 < s := by linarith
  have hb : 0 ≤ b' := by norm_num [b']
  have ha := α_nonneg hs' hb
  have h₁ : α s b' ^ 2 ≤ (1 + 2 * b' / (s - 4)) ^ 2 - 1 := by
    rw [← cosh_α hs' hb, ← Real.sinh_sq]
    exact pow_le_pow_left₀ ha (Real.self_le_sinh_iff.mpr ha) 2
  have h₂ : s * (2 * b' / (s - 4)) ≤ 12 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s - 4)]
    unfold b'
    linarith
  have h₃ : 0 ≤ 2 * b' / (s - 4) := div_nonneg (by positivity) (by linarith)
  have h₄ : 2 * b' / (s - 4) ≤ 1 := (div_le_one (by linarith : 0 < s - 4)).mpr (by
    unfold b'
    linarith)
  have h₅ : α s b' ^ 2 ≤ 3 * (2 * b' / (s - 4)) := by nlinarith
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, sq_sqrt hs₀.le]
  linarith [mul_le_mul_of_nonneg_left h₅ hs₀.le]

/-- The extra exponential cost of `A √(s log s) + 1` degrees is eventually
smaller than any given positive power of the energy. -/
theorem cutoff_cost (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, (A * √(s * log s) + 1) * α s b' ≤ δ * log s := by
  have ht : Tendsto (fun s : ℝ => √(log s)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (16 : ℝ), ht.eventually
    (eventually_ge_atTop (max 1 (6 * (|A| + 1) / δ)))] with s hs hl
  have hl' : 1 ≤ √(log s) ∧ 6 * (|A| + 1) / δ ≤ √(log s) := max_le_iff.mp hl
  have hs' : 1 ≤ √s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have ha := α_nonneg (s := s) (by linarith) (t := b') (by norm_num [b'])
  have ha' : 1 ≤ √s * √(log s) := one_le_mul_of_one_le_of_one_le hs' hl'.1
  rw [sqrt_mul (by linarith : 0 ≤ s)]
  calc
    _ ≤ ((|A| + 1) * (√s * √(log s))) * α s b' :=
      mul_le_mul_of_nonneg_right (by
        linarith [mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity : 0 ≤ √s * √(log s))]) ha
    _ = (√s * α s b') * (|A| + 1) * √(log s) := by ring
    _ ≤ 6 * (|A| + 1) * √(log s) := by gcongr; exact α_sqrt_le hs
    _ ≤ (√(log s) * δ) * √(log s) := by
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hl'.2) (sqrt_nonneg _)
    _ = δ * log s := by
      rw [mul_comm _ δ, mul_assoc, Real.mul_self_sqrt (log_nonneg (by linarith))]

theorem cutoff_exp (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ l : ℕ,
      s ^ (-δ) * exp (-(l : ℝ) * α s τ) ^ 2 ≤
        exp (-((l : ℝ) + A * √(s * log s) + 1) * α s b') := by
  filter_upwards [eventually_gt_atTop (4 : ℝ), cutoff_cost A hδ] with s hs h l
  rw [Real.rpow_def_of_pos (by linarith : 0 < s), sq, ← exp_add, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (α_double hs) (Nat.cast_nonneg (α := ℝ) l)]

/-- Fixed-contour uniform slack for all spins. The spin-independent onset is chosen
before the positive coupling. The two input estimates are the remaining analytic tasks. -/
theorem uniform_fixed (C R M N A : ℝ) {c' : ℝ} (hc : 0 < c') :
    ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Icc 0 R, ∀ l : ℕ, ∀ z : ℂ,
      ‖z‖ ≤ C * ε ^ 2 * log s ^ M * s ^ (p τ - 1) * exp (-(l : ℝ) * α s τ) →
      c' * ε ^ 2 * log s ^ N * s ^ (-κ * φ b) *
        exp (-((l : ℝ) + A * √(s * log s) + 1) * α s b') ≤ z.im →
      ‖z‖ ^ 2 ≤ z.im / 4 := by
  have hδ : (0 : ℝ) < 1 / 2000 := by norm_num
  filter_upwards [eventually_gt_atTop (1 : ℝ), cutoff_exp A hδ,
    uniform_power C R M N (show (0 : ℝ) ≤ 4 by norm_num) hc hδ] with s hs he hp
  intro ε hε l z hu hd
  have hs' := zero_lt_one.trans hs
  have hl := log_pos hs
  have hf := hp ε hε (p τ - 1) (-κ * φ b + -(1 / 2000)) (by linarith [fixed_gap])
  rw [Real.rpow_add hs'] at hf
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
  calc
    4 * ‖z‖ ^ 2 ≤ 4 * (C * ε ^ 2 * log s ^ M * s ^ (p τ - 1) * exp (-(l : ℝ) * α s τ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by norm_num)
    _ = 4 * (C * ε ^ 2 * log s ^ M * s ^ (p τ - 1)) ^ 2 * exp (-(l : ℝ) * α s τ) ^ 2 := by
      rw [mul_pow]
      ring
    _ ≤ c' * ε ^ 2 * log s ^ N * (s ^ (-κ * φ b) * s ^ (-(1 / 2000) : ℝ)) *
        exp (-(l : ℝ) * α s τ) ^ 2 := mul_le_mul_of_nonneg_right hf (sq_nonneg _)
    _ = c' * ε ^ 2 * log s ^ N * s ^ (-κ * φ b) *
        (s ^ (-(1 / 2000) : ℝ) * exp (-(l : ℝ) * α s τ) ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (he l) (by positivity)).trans hd

/-- Translate the integer degree cap into the lower power of the energy.
The constant absorbs the baseline degree and any bounded interpolation shift. -/
theorem degree_floor {s B : ℝ} {n : ℕ} (hs : 0 < s)
    (hn : n ≤ κ * log s + B) :
    exp (-B * φ b) * s ^ (-κ * φ b) ≤ (r 0 / r b) ^ n := by
  have hφ : 0 ≤ φ b := by
    apply le_trans _ (φ_bounds (t := b) ⟨by norm_num [b], le_rfl⟩).1
    norm_num [b, c]
  have hr : 0 < r 0 / r b := div_pos (r_pos _) (r_pos _)
  rw [Real.rpow_def_of_pos hs, ← exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hr,
    log_ratio, φ_zero, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hn hφ]

end Froissart.Rate
