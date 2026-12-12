module

public import Froissart.RateClosure
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summable series of bounded positive Legendre limits

Use the m-th approximant of each of the first m terms. Tannery's theorem
applies at every angle under the given summable majorant. A shifted factorial
series covers the first moments of convolution powers starting with n = 1.
-/

@[expose] public section

noncomputable section

open Set Filter Finset
open scoped Topology

namespace Froissart.Rate

variable {C B d : ℝ} {f g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {c : ℕ → ℝ}

theorem PosLimit.mono (hf : PosLimit C f) (h : C ≤ B) : PosLimit B f := by
  obtain ⟨hc,P,hp,hb,hl⟩ := hf
  exact ⟨hc.trans h, P, hp, fun n u hu => (hb n u hu).trans h, hl⟩

theorem PosLimit.div_const (hf : PosLimit C f) (hd : 0 ≤ d) :
    PosLimit (C / d) (fun u => f u / d) := by
  simpa only [div_eq_mul_inv] using hf.mul (PosLimit.const (inv_nonneg.mpr hd))

theorem PosLimit.summable (hG : ∀ n, PosLimit (c n) (G n)) (hc : Summable c)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : Summable (fun n => G n u) := by
  apply hc.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs]
  exact (hG n).bound hu

/-- The bound is summable in the outer index, while the approximating
degrees of the individual positive expansions are unrestricted. -/
theorem PosLimit.tsum (hG : ∀ n, PosLimit (c n) (G n)) (hc : Summable c) :
    PosLimit (∑' n, c n) (fun u => ∑' n, G n u) := by
  have h₀ (n : ℕ) : 0 ≤ c n := (hG n).1
  choose P hp hb hl using fun n => (hG n).2
  refine ⟨tsum_nonneg h₀, fun m u => ∑ n ∈ range m, P n m u,
    fun m => PosExpansion.sum (fun n _ => hp n m), ?_, ?_⟩
  · intro m u hu
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun n _ => hb n m u hu)).trans
      (hc.sum_le_tsum (range m) (fun n _ => h₀ n)))
  · intro u hu
    let A (m n : ℕ) := if n ∈ range m then P n m u else 0
    have hab (n : ℕ) : Tendsto (fun m => A m n) atTop (𝓝 (G n u)) := by
      refine (hl n u hu).congr' ?_
      filter_upwards [eventually_gt_atTop n] with m hm
      simp only [A, Finset.mem_range, ite_eq_left hm]
    have hbound (m n : ℕ) : ‖A m n‖ ≤ c n := by
      rw [Real.norm_eq_abs]
      dsimp only [A]
      split
      · exact hb n m u hu
      · rw [abs_zero]; exact h₀ n
    have hlim : Tendsto (fun m => ∑' n, A m n) atTop (𝓝 (∑' n, G n u)) :=
      tendsto_tsum_of_dominated_convergence (f := A) (g := fun n => G n u)
        hc hab (Eventually.of_forall hbound)
    refine hlim.congr' (Eventually.of_forall fun m => ?_)
    rw [tsum_eq_sum (f := A m) (s := range m) (fun n hn => by simp only [A, if_neg hn])]
    exact sum_congr rfl fun n hn => by simp only [A, if_pos hn]

/-- A version for a specified sum, requiring its identity only on the
physical angular interval. -/
theorem PosLimit.of_hasSum (hG : ∀ n, PosLimit (c n) (G n)) (hc : HasSum c C)
    (hg : ∀ u ∈ Icc (-1 : ℝ) 1, HasSum (fun n => G n u) (g u)) :
    PosLimit C g := by
  rw [← hc.tsum_eq]
  exact (PosLimit.tsum hG hc.summable).congr fun u hu => (hg u hu).tsum_eq

private theorem real_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem PosLimit.exp (hf : PosLimit C f) :
    PosLimit (Real.exp C) (fun u => Real.exp (f u)) := by
  have h (n : ℕ) := (hf.pow n).div_const (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))
  exact PosLimit.of_hasSum h (real_exp_series C) (fun u _ => real_exp_series (f u))

/-- A factorial series whose coefficients are angular functions. -/
theorem PosLimit.expSeries (hf : PosLimit C f) (hG : ∀ n, PosLimit (c n) (G n))
    (hc : Summable (fun n : ℕ => C ^ n / (n.factorial : ℝ) * c n)) :
    PosLimit (∑' n : ℕ, C ^ n / (n.factorial : ℝ) * c n)
      (fun u => ∑' n : ℕ, f u ^ n / (n.factorial : ℝ) * G n u) :=
  PosLimit.tsum (fun n =>
    ((hf.pow n).div_const (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))).mul (hG n)) hc

/-- The first moment of the (n+1)-st convolution power has a factor n+1
that cancels the last factor in the denominator. No division by d is used. -/
theorem shifted_factorial_hasSum (C B d : ℝ) :
    HasSum (fun n : ℕ => C ^ (n + 1) / ((n + 1).factorial : ℝ) *
      (((n : ℝ) + 1) * B * d ^ n)) (C * B * Real.exp (C * d)) := by
  have he : (fun n : ℕ => C ^ (n + 1) / ((n + 1).factorial : ℝ) *
      (((n : ℝ) + 1) * B * d ^ n)) =
      fun n : ℕ => C * B * ((C * d) ^ n / (n.factorial : ℝ)) := by
    funext n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, mul_pow]
    have hn : 0 < (n.factorial : ℝ) := by positivity
    field_simp
    <;> ring
  rw [he]
  exact (real_exp_series (C * d)).mul_left (C * B)

theorem PosLimit.expSeries_succ (hf : PosLimit C f)
    (hG : ∀ n : ℕ, PosLimit (((n : ℝ) + 1) * B * d ^ n) (G n)) :
    PosLimit (C * B * Real.exp (C * d)) (fun u =>
      ∑' n : ℕ, f u ^ (n + 1) / ((n + 1).factorial : ℝ) * G n u) := by
  have h (n : ℕ) := ((hf.pow (n + 1)).div_const
    (by positivity : (0 : ℝ) ≤ ((n + 1).factorial : ℝ))).mul (hG n)
  have hc := shifted_factorial_hasSum C B d
  rw [← hc.tsum_eq]
  exact PosLimit.tsum h hc.summable

/-- The exponential prefactor in the absorptive part cancels the
dependence of the final exponential bound on the mass d. -/
theorem PosLimit.expWeighted (hf : PosLimit C f) (hd : d ≤ 1)
    (hG : ∀ n : ℕ, PosLimit (((n : ℝ) + 1) * B * d ^ n) (G n)) :
    PosLimit (C / 2 * B * Real.exp (C / 2)) (fun u =>
      Real.exp ((1 - d) * (f u / 2)) *
        ∑' n : ℕ, (f u / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * G n u) := by
  have hh := hf.div_const (by norm_num : (0 : ℝ) ≤ 2)
  have h := ((PosLimit.const (sub_nonneg.mpr hd)).mul hh).exp.mul
    (hh.expSeries_succ hG)
  rw [mul_left_comm (Real.exp ((1 - d) * (C / 2))) (C / 2 * B), ← Real.exp_add,
    show (1 - d) * (C / 2) + C / 2 * d = C / 2 by ring] at h
  exact h

end Froissart.Rate
