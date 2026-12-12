module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform separation of the two intermediate-spin rates

The conformal coordinate and the two variational problems are those of
`existence-proof.md`, “Fixed construction data” and “Uniform high-energy inequality”.
A transfer `t` on the lower side can be tested at `t / 4` on the upper side.
This cancels the spin term identically, even if either minimum is at an endpoint.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Rate

/-- Midpoint of the heavy interval `[18.5, 20]`. -/
def c : ℝ := 77 / 4

/-- Half-width of the heavy interval. -/
def d : ℝ := 3 / 4

/-- Right endpoint of the light interval `[4.05, 4.1]`. -/
def b : ℝ := 41 / 10

/-- Power of the forward correction. -/
def q₀ : ℝ := 49 / 50

/-- Logarithmic growth coefficient of the filter degree. -/
def κ : ℝ := 1 / 10

/-- The positive conformal coordinate on the real axis to the left of the heavy interval. -/
def r (t : ℝ) : ℝ := exp (-arcosh ((c - t) / d))

/-- The radical controlling the derivative of the logarithm. -/
def D (t : ℝ) : ℝ := √((c - t) ^ 2 - d ^ 2)

/-- Logarithmic increment of the conformal coordinate, normalized at zero transfer. -/
def φ (t : ℝ) : ℝ := log (r t / r 0)

/-- Energy exponent for a row at fixed transfer. -/
def p (t : ℝ) : ℝ := q₀ + κ * φ t

/-- Exponent of the heavy compensator. -/
def P₀ : ℝ := q₀ + κ * log (1 / r 0)

/-- Upper exponent, before subtracting the projection power of one. -/
def U (lam : ℝ) : ℝ := sInf ((fun t => p t - 2 * lam * √t) '' Icc 0 2)

/-- Lower exponent for a spectral floor of order `s`. -/
def L (lam : ℝ) : ℝ :=
  1 + sInf ((fun t => κ * log (r t / r b) - 2 * lam * √t) '' Icc 0 b)

theorem r_pos (t : ℝ) : 0 < r t := exp_pos _

theorem log_ratio (t u : ℝ) : log (r t / r u) = φ t - φ u := by
  unfold φ
  rw [log_div (r_pos t).ne' (r_pos u).ne', log_div (r_pos t).ne' (r_pos 0).ne',
    log_div (r_pos u).ne' (r_pos 0).ne']
  ring

@[simp] theorem φ_zero : φ 0 = 0 := by
  simp [φ, (r_pos 0).ne']

@[simp] theorem p_zero : p 0 = q₀ := by simp [p]

theorem φ_eq (t : ℝ) : φ t = arcosh (c / d) - arcosh ((c - t) / d) := by
  rw [φ, log_div (r_pos t).ne' (r_pos 0).ne']
  simp only [r, log_exp, sub_zero]
  ring

theorem hasDerivAt_φ {t : ℝ} (ht : t < c - d) : HasDerivAt φ (1 / D t) t := by
  have hd : 0 < d := by norm_num [d]
  have ht' : 1 < (c - t) / d := (one_lt_div hd).mpr (by linarith)
  have hf : HasDerivAt (fun x => (c - x) / d) (-1 / d) t :=
    ((hasDerivAt_id' t).const_sub c).div_const d
  have h := ((Real.hasDerivAt_arcosh ht').comp t hf).const_sub (arcosh (c / d))
  rw [show φ = fun x => arcosh (c / d) - arcosh ((c - x) / d) from funext φ_eq]
  convert h using 1
  · rfl
  unfold D
  rw [show ((c - t) / d) ^ 2 - 1 = ((c - t) ^ 2 - d ^ 2) / d ^ 2 by
    field_simp, Real.sqrt_div' _ (sq_nonneg d), Real.sqrt_sq hd.le]
  rw [inv_div]
  field_simp

theorem continuousOn_φ {a : ℝ} (ha : a < c - d) : ContinuousOn φ (Icc 0 a) :=
  fun _ hx => (hasDerivAt_φ (hx.2.trans_lt ha)).continuousAt.continuousWithinAt

theorem D_gt_fifteen {t : ℝ} (ht : t ≤ b) : 15 < D t := by
  apply lt_sqrt_of_sq_lt
  unfold b at ht
  unfold c d
  nlinarith [sq_nonneg (41 / 10 - t)]

theorem D_lt {t : ℝ} (ht : t < c) : D t < c - t := by
  rw [D, Real.sqrt_lt' (sub_pos.mpr ht)]
  exact sub_lt_self _ (by norm_num [d])

/-- Slope bounds used both in checking the numerical parameters and in moving `t` to `t/4`. -/
theorem φ_slope {x y : ℝ} (hxy : x < y) (hy : y ≤ b) :
    (y - x) / (c - x) < φ y - φ x ∧ φ y - φ x < (y - x) / 15 := by
  have hbc : b < c - d := by norm_num [b, c, d]
  have hderiv (z : ℝ) (hz : z ≤ y) := hasDerivAt_φ ((hz.trans hy).trans_lt hbc)
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope φ (fun t => 1 / D t) hxy
    (fun z hz => (hderiv z hz.2).continuousAt.continuousWithinAt)
    (fun z hz => hderiv z hz.2.le)
  have h₁ := D_gt_fifteen (hz.2.le.trans hy)
  have h₂ := D_lt (t := z) (hz.2.trans (hy.trans_lt (by norm_num [b, c])))
  have hdx : D z < c - x := by linarith [hz.1]
  have he : φ y - φ x = (y - x) / D z := by
    rw [← (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp heq]
    ring
  rw [he]
  exact ⟨div_lt_div_of_pos_left (sub_pos.mpr hxy) (by linarith) hdx,
    div_lt_div_of_pos_left (sub_pos.mpr hxy) (by norm_num) h₁⟩

theorem φ_bounds {t : ℝ} (ht : t ∈ Icc 0 b) : t / c ≤ φ t ∧ φ t ≤ t / 15 := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h]
  · simpa only [sub_zero, φ_zero] using And.intro
      (φ_slope h ht.2).1.le (φ_slope h ht.2).2.le

theorem φ_quarter {t : ℝ} (ht : t ∈ Icc 0 b) : 2 * φ (t / 4) ≤ φ t := by
  have ht' : t / 4 ∈ Icc 0 b := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  have h := (φ_bounds ht).1
  unfold c at h
  linarith [ht.1, (φ_bounds ht').2]

theorem p_four : 1001 / 1000 < p 4 := by
  have h₁ := (φ_slope (x := 0) (y := 2) (by norm_num) (by norm_num [b])).1
  have h₂ := (φ_slope (x := 2) (y := 4) (by norm_num) (by norm_num [b])).1
  rw [φ_zero] at h₁
  unfold c at h₁ h₂
  unfold p q₀ κ
  linarith

theorem p_cap {t : ℝ} (ht : t ∈ Icc 0 2) : q₀ ≤ p t ∧ p t < 1 := by
  have h := φ_bounds (t := t) ⟨ht.1, ht.2.trans (by norm_num [b])⟩
  unfold c at h
  unfold p q₀ κ
  constructor <;> linarith [ht.1, ht.2, h.1, h.2]

theorem P₀_lt : P₀ < 3 / 2 := by
  have hex : 52 < exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
    calc
      52 < (27 / 10 : ℝ) ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4
  have h : arcosh (c / d) < 4 := by
    rw [← exp_lt_exp, exp_arcosh (by norm_num [c, d])]
    apply lt_trans _ hex
    unfold c d
    have hs : √(((77 / 4) / (3 / 4) : ℝ) ^ 2 - 1) < 26 := by
      rw [sqrt_lt' (by norm_num)]
      norm_num
    linarith
  rw [P₀, one_div, log_inv, r, log_exp, sub_zero]
  unfold q₀ κ
  linarith

theorem p_le_P₀ {t : ℝ} (ht : t ≤ c - d) : p t ≤ P₀ := by
  have h : 1 ≤ (c - t) / d := (one_le_div (by norm_num [d] : 0 < d)).mpr (by linarith)
  rw [p, φ_eq, P₀, one_div, log_inv, r, log_exp, sub_zero]
  unfold κ
  linarith [arcosh_nonneg h]

theorem U_le (lam : ℝ) {t : ℝ} (ht : t ∈ Icc 0 2) :
    U lam ≤ p t - 2 * lam * √t := by
  have hφ := continuousOn_φ (a := 2) (by norm_num [c, d])
  have hp : ContinuousOn p (Icc 0 2) := continuousOn_const.add (continuousOn_const.mul hφ)
  exact csInf_le (isCompact_Icc.bddBelow_image
    (hp.sub (continuousOn_const.mul Real.continuous_sqrt.continuousOn))) (mem_image_of_mem _ ht)

theorem le_L (lam a : ℝ)
    (h : ∀ t ∈ Icc 0 b, a ≤ 1 + (κ * log (r t / r b) - 2 * lam * √t)) : a ≤ L lam := by
  rw [L, ← sub_le_iff_le_add']
  apply le_csInf ((nonempty_Icc.mpr (by norm_num [b] : 0 ≤ b)).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact (sub_le_iff_le_add').mpr (h t ht)

/-- Sharp bound in terms of the zero-spin increment. No minimizer or spin restriction is needed. -/
theorem gap_le (lam : ℝ) : 2 * U lam - L lam - 1 ≤ 2 * q₀ - 2 + κ * φ b := by
  suffices h : 2 * U lam - 1 - (2 * q₀ - 2 + κ * φ b) ≤ L lam by linarith
  apply le_L
  intro t ht
  have ht' : t / 4 ∈ Icc (0 : ℝ) 2 := ⟨by linarith [ht.1], by
    have h := ht.2
    unfold b at h
    linarith⟩
  have hu := U_le lam ht'
  rw [Real.sqrt_div ht.1, show √(4 : ℝ) = 2 by
    exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num), p] at hu
  rw [log_ratio]
  unfold κ at hu ⊢
  linarith [φ_quarter ht]

/-- A strict rational margin, uniform in the rescaled spin. -/
theorem gap (lam : ℝ) : 2 * U lam - L lam - 1 < -(19 / 1500) := by
  apply (gap_le lam).trans_lt
  have h := (φ_slope (x := 0) (y := b) (by norm_num [b]) le_rfl).2
  rw [φ_zero, sub_zero, sub_zero] at h
  unfold b at h ⊢
  unfold q₀ κ
  linarith

end Froissart.Rate
