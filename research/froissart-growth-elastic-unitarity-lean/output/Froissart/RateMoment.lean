module

public import Froissart.RatePair
public import Froissart.RatePositive
public import Froissart.RateFixed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A resolvent lower bound uniform in every external spin

At most half of the mass of each polynomial approximant can lie beyond
`A √(s log s)`. One-term lower bounds for the resolvent therefore survive
multiplication by the entire filter power. The limiting argument only uses
bounded convergence on the real interval.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- Test the conformal power against a continuous function with nonnegative
Legendre coefficients bounded below up to a real degree cutoff. -/
theorem moment_lower {s H F : ℝ} {n : ℕ} {g : ℝ → ℝ}
    (hs : 4 < s) (hH : 0 < H) (hF : 0 ≤ F) (hn : 4 * s * n ≤ H ^ 2)
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (hnn : ∀ k : ℕ, 0 ≤ pair (legendre k) g)
    (hlo : ∀ k : ℕ, (k : ℝ) ≤ H → F ≤ pair (legendre k) g) :
    F * r 0 ^ n / 2 ≤ pair (fun z => r ((s - 4) / 2 * (z - 1)) ^ n) g := by
  let P := fun m z => approx s m z ^ n
  have hp (m : ℕ) : PosExpansion (P m) := (approx_positive hs m).pow n
  have hconv : Tendsto (fun m => P m 1) atTop (𝓝 (r 0 ^ n)) := by
    simpa only [P, sub_self, mul_zero] using
      approx_pow_tendsto hs n (z := 1) (by norm_num)
  have hlim := pair_tendsto (F := P) (fun m => (hp m).continuous.continuousOn) hg
    (fun m _ hz => approx_pow_bound hs m n hz) (fun _ hz => approx_pow_tendsto hs n hz)
  apply le_of_tendsto_of_tendsto ((hconv.const_mul F).div_const 2) hlim
  refine Eventually.of_forall fun m => ?_
  obtain ⟨v, hd, hv⟩ := approx_pow_deriv hs m n
  have hm : 4 * v ≤ H ^ 2 * P m 1 := by
    have hp₀ : 0 ≤ P m 1 := pow_nonneg (approx_one_nonneg hs m) n
    change v ≤ s * ↑n * P m 1 at hv
    linarith only [hv, mul_le_mul_of_nonneg_right hn hp₀]
  obtain ⟨S, w, hw, he⟩ := hp m
  change F * P m 1 / 2 ≤ pair (P m) g
  rw [pair_expansion he hg]
  exact markov_lower (g := fun k => pair (legendre k) g) hw he hd hH hF hm hnn hlo

/-- A fixed real slope budget allows every integer degree beneath the logarithmic cap.
The input on a single pair of Legendre polynomials can be obtained by polynomial
division, orthogonality and the Heine integral on a short interval. -/
theorem resolvent_lower {s A c' x : ℝ} {n : ℕ}
    (hs : 4 < s) (hA : 0 < A) (hc : 0 ≤ c') (hx : 1 < x)
    (hn : (n : ℝ) ≤ A ^ 2 / 4 * log s) (l : ℕ)
    (h : ∀ k : ℕ, c' * exp (-(((max l k : ℕ) : ℝ) + 1) * α s b') ≤
      1 / 2 * ∫ t in (-1 : ℝ)..1, legendre k t * legendre l t / (x - t)) :
    c' * exp (-((l : ℝ) + A * √(s * log s) + 1) * α s b') * r 0 ^ n / 2 ≤
      1 / 2 * ∫ t in (-1 : ℝ)..1,
        r ((s - 4) / 2 * (t - 1)) ^ n * legendre l t / (x - t) := by
  let H := A * √(s * log s)
  let g := fun t => legendre l t / (x - t)
  have hs' : 0 < s := by linarith
  have hl := Real.log_pos (by linarith : 1 < s)
  have hH : 0 < H := by unfold H; positivity
  have hcut : 4 * s * n ≤ H ^ 2 := by
    unfold H
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hn hs'.le]
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    (continuous_legendre l).continuousOn.div (continuousOn_const.sub (continuousOn_id' _))
      fun t ht => sub_ne_zero.mpr (ht.2.trans_lt hx).ne'
  have hbase (k : ℕ) : c' * exp (-(((max l k : ℕ) : ℝ) + 1) * α s b') ≤
      pair (legendre k) g := by
    simpa only [pair, g, mul_div_assoc] using h k
  have ha := α_nonneg hs (t := b') (by norm_num [b'])
  have hlow (k : ℕ) (hk : (k : ℝ) ≤ H) :
      c' * exp (-((l : ℝ) + H + 1) * α s b') ≤ pair (legendre k) g := by
    apply le_trans _ (hbase k)
    have hmax : ((max l k : ℕ) : ℝ) ≤ (l : ℝ) + H := by
      rw [Nat.cast_max]
      exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hmax]) ha)) hc
  have hnn (k : ℕ) : 0 ≤ pair (legendre k) g :=
    (mul_nonneg hc (exp_pos _).le).trans (hbase k)
  simpa only [pair, g, mul_div_assoc, H] using
    moment_lower hs hH (mul_nonneg hc (exp_pos _).le) hcut hg hnn hlow

end Froissart.Rate
