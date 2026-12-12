module

public import Froissart.RatePair
public import Froissart.SeedMoment
public import Froissart.SeedSquare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sinc has nonnegative angular coefficients, including at zero frequency

The half-pairing of the physical sinc with the nth Legendre polynomial is
the square of a real series. The projection is computed on finite Taylor
polynomials, then passed to the limit with an integrable majorant. This
includes z = 1, negative frequencies and a = 0.
-/

@[expose] public section

noncomputable section

open Set Finset MeasureTheory Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedSinc

def coeff (a : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * (2*a)^(2*k) / (2*k+1).factorial

def jet (b : ℕ → ℝ) (N : ℕ) (z : ℝ) :=
  ∑ k ∈ range N, b k * ((1-z)/2)^k

/-- The removable value is the constant term of the same power series. -/
theorem hasSum_sinc (x : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ)^k * x^(2*k) / (2*k+1).factorial) (Real.sinc x) := by
  by_cases hx : x = 0
  · subst x
    have h₀ (k : ℕ) (hk : k ≠ 0) :
        (-1 : ℝ)^k * (0:ℝ)^(2*k) / (2*k+1).factorial = 0 := by
      rw [zero_pow (mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk),mul_zero,zero_div]
    simpa using (hasSum_single
      (f := fun k : ℕ ↦ (-1 : ℝ)^k * (0:ℝ)^(2*k) / (2*k+1).factorial) 0 h₀)
  rw [Real.sinc_of_ne_zero hx]
  refine ((Real.hasSum_sin x).div_const x).congr_fun fun k ↦ ?_
  rw [pow_succ x (2*k),← mul_assoc,div_right_comm,mul_div_cancel_right₀ _ hx]

theorem coeff_abs_summable (a : ℝ) : Summable (fun k ↦ |coeff a k|) :=
  (hasSum_sinc (2*a)).summable.abs

theorem angular_series (a : ℝ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ coeff a k * ((1-z)/2)^k)
      (Real.sinc (2*a*Real.sqrt ((1-z)/2))) := by
  refine (hasSum_sinc (2*a*Real.sqrt ((1-z)/2))).congr_fun fun k ↦ ?_
  rw [coeff,mul_pow (2*a) (Real.sqrt ((1-z)/2)),
    pow_mul (Real.sqrt ((1-z)/2)) 2 k, Real.sq_sqrt (by linarith [hz.2])]
  ring

theorem jet_continuous (b : ℕ → ℝ) (N : ℕ) : Continuous (jet b N) := by
  unfold jet
  exact continuous_finsetSum _ fun _ _ ↦ by fun_prop

theorem jet_bound (a : ℝ) (N : ℕ) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    |jet (coeff a) N z| ≤ ∑' k, |coeff a k| := by
  have ht : |(1-z)/2| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hz.1,hz.2])
  unfold jet
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    ((coeff_abs_summable a).sum_le_tsum (range N) (fun _ _ ↦ abs_nonneg _)))
  intro k _
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

/-- Projection of an arbitrary polynomial in the transfer variable (1-z)/2. -/
theorem pair_jet (b : ℕ → ℝ) (N n : ℕ) :
    Rate.pair (jet b N) (legendre n) = ∑ k ∈ range N, b k * SeedMoment.moment n k := by
  have hi : ∀ k ∈ range N, IntervalIntegrable
      (fun z : ℝ ↦ b k * ((1-z)/2)^k * legendre n z) volume (-1) 1 := by
    intro k _
    exact ((show Continuous (fun z : ℝ ↦ b k * ((1-z)/2)^k) by fun_prop).mul
      (continuous_legendre n)).intervalIntegrable _ _
  unfold Rate.pair jet
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum hi,Finset.mul_sum]
  exact sum_congr rfl fun k _ ↦ Rate.pair_smul (b k) (fun z ↦ ((1-z)/2)^k) (legendre n)

private theorem parity_cancel (n m : ℕ) (x d y : ℝ) :
    (-1 : ℝ)^(n+m) * x / d * ((-1 : ℝ)^n * y) = (-1 : ℝ)^m * x / d * y := by
  rw [pow_add]
  calc
    _ = ((-1 : ℝ)^n * (-1 : ℝ)^n) * ((-1 : ℝ)^m * x / d * y) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

/-- The first n transfer moments vanish. The remaining signed moments are
exactly the coefficients of the Cauchy product of the two real series. -/
theorem hasSum_moment (n : ℕ) (a : ℝ) :
    HasSum (fun k ↦ coeff a k * SeedMoment.moment n k)
      ((∑' i, SeedSquare.term n a i)^2) := by
  have hz : (∑ k ∈ range n, coeff a k * SeedMoment.moment n k) = 0 := by
    exact sum_eq_zero fun k hk ↦ by rw [SeedMoment.moment_zero (mem_range.mp hk),mul_zero]
  rw [← hasSum_nat_add_iff' n,hz,sub_zero]
  refine (SeedSquare.hasSum_square n a).congr_fun fun m ↦ ?_
  rw [Nat.add_comm m n,coeff,SeedMoment.moment_add,
    mul_div_assoc ((-1:ℝ)^n) (((n+m).factorial:ℝ)^2)]
  exact parity_cancel n m _ _ _

theorem pair_eq_square (n : ℕ) (a : ℝ) :
    Rate.pair (fun z ↦ Real.sinc (2*a*Real.sqrt ((1-z)/2))) (legendre n) =
      (∑' i, SeedSquare.term n a i)^2 := by
  have h : Tendsto (fun N ↦ Rate.pair (jet (coeff a) N) (legendre n)) atTop
      (𝓝 (Rate.pair (fun z ↦ Real.sinc (2*a*Real.sqrt ((1-z)/2))) (legendre n))) :=
    Rate.pair_tendsto (fun N ↦ (jet_continuous (coeff a) N).continuousOn)
      (continuous_legendre n).continuousOn (jet_bound a)
      (fun z hz ↦ (angular_series a hz).tendsto_sum_nat)
  simp_rw [pair_jet] at h
  exact tendsto_nhds_unique h (hasSum_moment n a).tendsto_sum_nat

theorem pair_nonneg (n : ℕ) (a : ℝ) :
    0 ≤ Rate.pair (fun z ↦ Real.sinc (2*a*Real.sqrt ((1-z)/2))) (legendre n) := by
  rw [pair_eq_square]
  exact sq_nonneg _

end Froissart.SeedSinc
