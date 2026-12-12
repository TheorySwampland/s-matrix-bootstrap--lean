module

public import Froissart.RateClosure
public import Froissart.Neumann
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd reflection difference and logarithmic closure

For each finite mixture, taking the difference from the reflected input
removes the even Legendre coefficients and doubles the odd ones. The
logarithm is treated by a single diagonal sequence of finite sums.
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

variable {C : ℝ} {f : ℝ → ℝ}

theorem PosExpansion.subReflected (hf : PosExpansion f) :
    PosExpansion (fun u => f u - f (-u)) := by
  obtain ⟨S,w,hw,he⟩ := hf
  refine ⟨S, fun k => (1 - (-1 : ℝ) ^ k) * w k, ?_, ?_⟩
  · intro k hk
    have hk' : (-1 : ℝ) ^ k ≤ 1 :=
      (le_abs_self _).trans (by rw [abs_pow, abs_neg, abs_one, one_pow])
    exact mul_nonneg (sub_nonneg.mpr hk') (hw k hk)
  · intro u
    dsimp only
    rw [he u, he (-u), ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [legendre_neg]
    ring

theorem PosLimit.subReflected (hf : PosLimit C f) :
    PosLimit (C + C) (fun u => f u - f (-u)) := by
  have hn (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : -u ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨hc,P,hp,hb,hl⟩ := hf
  exact ⟨add_nonneg hc hc, fun n u => P n u - P n (-u),
    fun n => (hp n).subReflected,
    fun n u hu => (abs_sub _ _).trans (add_le_add (hb n u hu) (hb n _ (hn u hu))),
    fun u hu => (hl u hu).sub (hl _ (hn u hu))⟩

private def negLogApprox (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, t ^ (i + 1) / ((i : ℝ) + 1)

private theorem negLogApprox_positive (hf : PosExpansion f) (n : ℕ) :
    PosExpansion (fun u => negLogApprox n (f u)) := by
  simp only [negLogApprox, div_eq_inv_mul]
  apply PosExpansion.sum
  intro i _
  exact (hf.pow (i + 1)).smul (by positivity)

private theorem negLogApprox_bound (hC : C < 1) {t : ℝ} (ht : |t| ≤ C) (n : ℕ) :
    |negLogApprox n t| ≤ -log (1 - C) := by
  have h₀ := (abs_nonneg _).trans ht
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |C| < 1 by rwa [abs_of_nonneg h₀])
  unfold negLogApprox
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (sum_le_hasSum (range n) (fun _ _ => by positivity) hs))
  apply sum_le_sum
  intro i _
  rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)

private theorem negLogApprox_tendsto {P : ℕ → ℝ} {t : ℝ} (hC : C < 1)
    (hb : ∀ n, |P n| ≤ C) (hl : Tendsto P atTop (𝓝 t)) :
    Tendsto (fun n => negLogApprox n (P n)) atTop (𝓝 (-log (1 - t))) := by
  have h₀ := (abs_nonneg _).trans (hb 0)
  have ht : t < 1 := (le_abs_self _).trans_lt ((le_of_tendsto' hl.abs hb).trans_lt hC)
  have he : Tendsto (fun n => negLogApprox n (P n) + log (1 - P n)) atTop (𝓝 0) := by
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one h₀ hC).mul_const C).div_const (1 - C)
    rw [zero_mul, zero_div] at hlim
    refine squeeze_zero_norm ?_ hlim
    intro n
    rw [Real.norm_eq_abs]
    refine (Real.abs_log_sub_add_sum_range_le ((hb n).trans_lt hC) n).trans ?_
    rw [← pow_succ]
    exact div_le_div₀ (pow_nonneg h₀ _) (pow_le_pow_left₀ (abs_nonneg _) (hb n) _)
      (sub_pos.mpr hC) (sub_le_sub_left (hb n) _)
  have hlog := ((tendsto_const_nhds (x := (1 : ℝ))).sub hl).log (sub_pos.mpr ht).ne'
  simpa only [add_sub_cancel_right, zero_sub] using he.sub hlog

/-- If C < 1 then the logarithmic series has a fixed majorant at C.
Both the inner approximant and the Taylor order use the same index. -/
theorem PosLimit.negLog (hf : PosLimit C f) (hC : C < 1) :
    PosLimit (-log (1 - C)) (fun u => -log (1 - f u)) := by
  obtain ⟨h₀,P,hp,hb,hl⟩ := hf
  exact ⟨neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hC.le) (sub_le_self _ h₀)),
    fun n u => negLogApprox n (P n u),
    fun n => negLogApprox_positive (hp n) n,
    fun n u hu => negLogApprox_bound hC (hb n u hu) n,
    fun u hu => negLogApprox_tendsto (P := fun n => P n u) hC (fun n => hb n u hu) (hl u hu)⟩

end Froissart.Rate
