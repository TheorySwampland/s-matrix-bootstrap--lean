module

public import Froissart.Rate
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive polynomial approximants of the physical conformal coordinate

For a fixed physical energy the smaller Joukowski root is the fixed point of
a quadratic polynomial map. Its Picard iterates have nonnegative coefficients,
and their normalized derivative at the right endpoint is at most `s`.
This estimate is uniform in the iteration count. We use it to control the
Legendre mass of a power of the coordinate before taking the limit.
-/

@[expose] public section

noncomputable section

open Real Filter Set
open scoped Topology

namespace Froissart.Rate

def a (s : ℝ) : ℝ := d / (2 * c + s - 4)

def β (s : ℝ) : ℝ := (s - 4) / (2 * c + s - 4)

def ρ (s : ℝ) : ℝ := β s + 2 * a s

/-- Picard approximation in the angular variable. -/
def approx (s : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, z => a s + β s * z * approx s m z + a s * (approx s m z) ^ 2

variable {s : ℝ}

theorem a_pos (hs : 4 < s) : 0 < a s := by
  unfold a d c
  exact div_pos (by norm_num) (by linarith)

theorem β_pos (hs : 4 < s) : 0 < β s := by
  unfold β c
  exact div_pos (by linarith) (by linarith)

theorem ρ_mem (hs : 4 < s) : ρ s ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact add_pos (β_pos hs) (mul_pos (by norm_num) (a_pos hs))
  · have h : 0 < 2 * c + s - 4 := by unfold c; linarith
    rw [ρ, β, a, ← mul_div_assoc, ← add_div, div_lt_one h]
    unfold c d
    linarith

theorem ρ_scale (hs : 4 < s) : β s + ρ s * s ≤ s := by
  have h : 0 < 2 * c + s - 4 := by unfold c; linarith
  unfold ρ β a
  field_simp
  unfold c d
  linarith

theorem r_lt_one {t : ℝ} (ht : t < c - d) : r t < 1 := by
  rw [r, Real.exp_lt_one_iff, neg_lt_zero]
  exact Real.arcosh_pos ((one_lt_div (by norm_num [d] : 0 < d)).mpr (by linarith))

theorem r_le_zero {t : ℝ} (ht : t ≤ 0) : r t ≤ r 0 := by
  have hd : 0 < d := by norm_num [d]
  have hc : 0 < c := by norm_num [c]
  rw [r, r, sub_zero, exp_le_exp, neg_le_neg_iff, Real.arcosh_le_arcosh
    (div_pos hc hd) (div_pos (by linarith) hd)]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- The root identity, with no choice between the two roots left implicit. -/
theorem r_equation {t : ℝ} (ht : t ≤ c - d) :
    d + d * r t ^ 2 = 2 * (c - t) * r t := by
  have hd : 0 < d := by norm_num [d]
  have ht' : 1 ≤ (c - t) / d := (one_le_div hd).mpr (by linarith)
  have h : (r t + (r t)⁻¹) / 2 = (c - t) / d := by
    rw [show (r t + (r t)⁻¹) / 2 = cosh (-arcosh ((c - t) / d)) by
      rw [cosh_eq, exp_neg (-arcosh ((c - t) / d))]
      rfl, cosh_neg, cosh_arcosh ht']
  have hp := r_pos t
  field_simp at h
  linarith

theorem r_fixed (hs : 4 < s) {z : ℝ} (hz : z ≤ 1) :
    a s + β s * z * r ((s - 4) / 2 * (z - 1)) + a s * r ((s - 4) / 2 * (z - 1)) ^ 2 =
      r ((s - 4) / 2 * (z - 1)) := by
  have ht : (s - 4) / 2 * (z - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h := r_equation (ht.trans (by norm_num [c, d]))
  have hden : 0 < 2 * c + s - 4 := by unfold c; linarith
  rw [div_mul_eq_mul_div] at h
  unfold a β
  field_simp
  linarith

theorem approx_continuous (s : ℝ) (m : ℕ) : Continuous (approx s m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    rw [show approx s (m+1) =
        fun z => a s + β s * z * approx s m z + a s * (approx s m z) ^ 2 by
      funext z; rw [approx]]
    exact (continuous_const.add ((continuous_const.mul continuous_id').mul ih)).add
      (continuous_const.mul (ih.pow 2))

theorem approx_one_nonneg (hs : 4 < s) (m : ℕ) : 0 ≤ approx s m 1 := by
  have ha := a_pos hs
  have hb := β_pos hs
  induction m with
  | zero => rw [approx]
  | succ m ih => rw [approx]; positivity

theorem approx_one_mono (hs : 4 < s) (m : ℕ) : approx s m 1 ≤ approx s (m+1) 1 := by
  have ha := a_pos hs
  have hb := β_pos hs
  induction m with
  | zero => exact approx_one_nonneg hs _
  | succ m ih =>
    have hm := approx_one_nonneg hs m
    calc
      approx s (m + 1) 1 = a s + β s * 1 * approx s m 1 + a s * (approx s m 1) ^ 2 := by
        rw [approx]
      _ ≤ a s + β s * 1 * approx s (m+1) 1 + a s * (approx s (m+1) 1) ^ 2 := by gcongr
      _ = approx s (m + 1 + 1) 1 := by symm; rw [approx]

theorem approx_abs_le (hs : 4 < s) (m : ℕ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |approx s m z| ≤ r 0 := by
  have ha := a_pos hs
  have hb := β_pos hs
  have hz' : |z| ≤ 1 := abs_le.mpr hz
  have he := r_fixed hs (z := 1) le_rfl
  simp only [sub_self, mul_zero, mul_one] at he
  induction m with
  | zero => simpa only [approx, abs_zero] using (r_pos 0).le
  | succ m ih =>
    rw [approx]
    calc
      _ ≤ |a s| + |β s * z * approx s m z| + |a s * approx s m z ^ 2| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ a s + β s * 1 * r 0 + a s * r 0 ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos ha, abs_of_pos hb]
        gcongr
      _ = r 0 := by simpa only [mul_one] using he

theorem approx_error (hs : 4 < s) (m : ℕ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |approx s m z - r ((s - 4) / 2 * (z - 1))| ≤ ρ s ^ m := by
  let y := r ((s - 4) / 2 * (z - 1))
  have hy : 0 < y := r_pos _
  have hy' : y ≤ 1 := by
    have ht : (s - 4) / 2 * (z - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hz.2])
    exact (r_lt_one (ht.trans_lt (by norm_num [c, d]))).le
  have ha := a_pos hs
  have hb := β_pos hs
  have he : a s + β s * z * y + a s * y ^ 2 = y := r_fixed hs hz.2
  change |approx s m z - y| ≤ _
  induction m with
  | zero => simpa only [approx, zero_sub, abs_neg, abs_of_pos hy, pow_zero] using hy'
  | succ m ih =>
    have hra : |approx s m z| ≤ 1 := (approx_abs_le hs m hz).trans
      (r_lt_one (t := 0) (by norm_num [c, d])).le
    have hbz : |β s * z| ≤ β s := by
      rw [abs_mul, abs_of_pos hb]
      exact mul_le_of_le_one_right hb.le (abs_le.mpr hz)
    have hsum : |approx s m z + y| ≤ 2 := by
      apply (abs_add_le _ _).trans
      rw [abs_of_pos hy]
      linarith
    have hfac : |β s * z + a s * (approx s m z + y)| ≤ ρ s := by
      apply (abs_add_le _ _).trans
      rw [abs_mul (a s) _, abs_of_pos ha, ρ, mul_comm (2 : ℝ)]
      exact add_le_add hbz (mul_le_mul_of_nonneg_left hsum ha.le)
    rw [show approx s (m+1) z - y =
        (β s * z + a s * (approx s m z + y)) * (approx s m z - y) by
      rw [approx]
      linarith, abs_mul, pow_succ']
    exact mul_le_mul hfac ih (abs_nonneg _) (ρ_mem hs).1.le

theorem approx_uniform (hs : 4 < s) :
    TendstoUniformlyOn (approx s) (fun z => r ((s - 4) / 2 * (z - 1)))
      atTop (Icc (-1 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (ρ_mem hs).1.le (ρ_mem hs).2
  filter_upwards [hp.eventually (gt_mem_nhds hε)] with m hm z hz
  rw [dist_comm, Real.dist_eq]
  exact (approx_error hs m hz).trans_lt hm

theorem approx_pow_tendsto (hs : 4 < s) (n : ℕ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun m => approx s m z ^ n) atTop (𝓝 (r ((s - 4) / 2 * (z - 1)) ^ n)) :=
  ((approx_uniform hs).tendsto_at hz).pow n

theorem approx_pow_bound (hs : 4 < s) (m n : ℕ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |approx s m z ^ n| ≤ r 0 ^ n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (approx_abs_le hs m hz) n

/-- Uniform control of the first derivative at the forward endpoint.
No derivative of the limit or interchange of a derivative and an infinite sum is needed. -/
theorem approx_deriv (hs : 4 < s) (m : ℕ) :
    ∃ v : ℝ, HasDerivAt (approx s m) v 1 ∧ v ≤ s * approx s m 1 := by
  have ha := a_pos hs
  have hb := β_pos hs
  have hs' : 0 < s := by linarith
  induction m with
  | zero => exact ⟨0, hasDerivAt_const _ _, by simp [approx]⟩
  | succ m ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    have hm := approx_one_nonneg hs m
    have hm' : approx s m 1 ≤ 1 :=
      (le_abs_self _).trans ((approx_abs_le hs m (z := 1) (by norm_num)).trans
        (r_lt_one (t := 0) (by norm_num [c, d])).le)
    refine ⟨β s * approx s m 1 + (β s + 2 * a s * approx s m 1) * v, ?_, ?_⟩
    · have hd := ((hasDerivAt_const (1 : ℝ) (a s)).add
        (((hasDerivAt_id' (1 : ℝ)).const_mul (β s)).mul hv)).add ((hv.pow 2).const_mul (a s))
      rw [show approx s (m+1) =
          fun z => a s + β s * z * approx s m z + a s * (approx s m z) ^ 2 by
        funext z; rw [approx]]
      exact hd.congr_deriv (by norm_num; ring)
    · have hβ : β s + 2 * a s * approx s m 1 ≤ ρ s :=
        add_le_add_right (mul_le_of_le_one_right (by positivity) hm') _
      calc
        _ ≤ β s * approx s m 1 + (β s + 2 * a s * approx s m 1) * (s * approx s m 1) := by
          gcongr
        _ ≤ β s * approx s m 1 + ρ s * (s * approx s m 1) := by gcongr
        _ = (β s + ρ s * s) * approx s m 1 := by ring
        _ ≤ s * approx s m 1 := mul_le_mul_of_nonneg_right (ρ_scale hs) hm
        _ ≤ s * approx s (m+1) 1 := mul_le_mul_of_nonneg_left (approx_one_mono hs m) hs'.le

theorem approx_pow_deriv (hs : 4 < s) (m n : ℕ) :
    ∃ v : ℝ, HasDerivAt (fun z => approx s m z ^ n) v 1 ∧
      v ≤ s * n * approx s m 1 ^ n := by
  obtain ⟨u, hu, hu'⟩ := approx_deriv hs m
  have hm := approx_one_nonneg hs m
  induction n with
  | zero => exact ⟨0, by simpa using hasDerivAt_const (1 : ℝ) (1 : ℝ), by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    simp only [pow_succ, Nat.cast_succ]
    exact ⟨_, hv.mul hu, by
      linarith [mul_le_mul_of_nonneg_right hv' hm,
        mul_le_mul_of_nonneg_left hu' (pow_nonneg hm n)]⟩

end Froissart.Rate
