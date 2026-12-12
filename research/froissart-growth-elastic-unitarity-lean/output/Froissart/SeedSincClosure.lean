module

public import Froissart.SeedSinc
public import Froissart.RateClosure
public import Froissart.Orthogonal
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute and uniform Legendre expansion of the angular sinc

Each monomial in (1-z)/2 is a reflection of a positive Legendre polynomial
mixture with total mass one. This gives a summable bound on the full double
series. After transposition, the coefficients are the real squares from
SeedSinc times the multiplicity 2n+1.
-/

@[expose] public section

noncomputable section

open Set Finset Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedSinc

private def polyCoeff (n j : ℕ) : ℝ := (Polynomial.shiftedLegendre n).coeff j

private theorem pair_poly (m n : ℕ) :
    Rate.pair (legendre m) (legendre n) =
      ∑ j ∈ range (m+1), polyCoeff m j * SeedMoment.moment n j := by
  have he : legendre m = jet (polyCoeff m) (m+1) := by
    funext z
    rw [legendre, Polynomial.aeval_eq_sum_range, Polynomial.natDegree_shiftedLegendre]
    simp only [jet, polyCoeff, zsmul_eq_mul]
  exact (congrArg (fun f ↦ Rate.pair f (legendre n)) he).trans (pair_jet _ _ _)

theorem pair_offdiag {m n : ℕ} (h : m ≠ n) :
    Rate.pair (legendre m) (legendre n) = 0 := by
  have aux (i j : ℕ) (hij : i < j) : Rate.pair (legendre i) (legendre j) = 0 := by
    rw [pair_poly]
    exact sum_eq_zero fun k hk ↦ by
      rw [SeedMoment.moment_zero ((Nat.le_of_lt_succ (mem_range.mp hk)).trans_lt hij),mul_zero]
  rcases lt_or_gt_of_ne h with h|h
  · exact aux m n h
  exact (Rate.pair_comm _ _).trans (aux n m h)

/-- Half the integral norm squared. This normalization follows from just
the top monomial and its first nonzero moment. -/
theorem pair_diag (n : ℕ) : Rate.pair (legendre n) (legendre n) = 1 / (2*(n:ℝ)+1) := by
  have hz : (∑ k ∈ range n, polyCoeff n k * SeedMoment.moment n k) = 0 :=
    sum_eq_zero fun k hk ↦ by rw [SeedMoment.moment_zero (mem_range.mp hk),mul_zero]
  have hm : SeedMoment.moment n n =
      (-1:ℝ)^n * (n.factorial : ℝ)^2 / ((2*n+1).factorial : ℝ) := by
    simpa only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul] using
      SeedMoment.moment_add n 0
  have hn : polyCoeff n n = (-1:ℝ)^n * ((n+n).choose n : ℝ) := by
    simp [polyCoeff,Polynomial.coeff_shiftedLegendre]
  have hs : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  have hc : ((n+n).choose n : ℝ) * n.factorial * n.factorial =
      ((2*n).factorial : ℝ) := by
    rw [two_mul]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
  have hp : 0 < ((2*n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [pair_poly, sum_range_succ, hz, zero_add, hn, hm]
  calc
    _ = ((-1:ℝ)^n * (-1:ℝ)^n) *
        (((n+n).choose n : ℝ) * n.factorial * n.factorial) / (2*n+1).factorial := by ring
    _ = _ := by
      rw [hs,one_mul,hc,Nat.factorial_succ]
      push_cast
      field_simp
      <;> ring

/-- The nth Legendre weight of the kth transfer monomial. -/
def monomialWeight (k n : ℕ) := (2*(n:ℝ)+1) * SeedMoment.moment n k

private theorem reflected_power (k : ℕ) :
    Rate.PosExpansion (fun z ↦ ((1+z)/2)^k) := by
  have hp := ((Rate.PosExpansion.const zero_le_one).add Rate.PosExpansion.id).smul
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [show (fun z : ℝ ↦ ((1+z)/2)^k) = (fun z ↦ (1/2*(1+z))^k) by funext z; ring]
  exact hp.pow k

/-- Reflection preserves the absolute mass of each finite expansion.
The bound is uniform in the degree. -/
theorem monomial_expansion (k : ℕ) :
    (∀ z : ℝ, HasSum (fun n ↦ monomialWeight k n * legendre n z) (((1-z)/2)^k)) ∧
      HasSum (fun n ↦ |monomialWeight k n|) 1 := by
  obtain ⟨S,b,hb,he⟩ := reflected_power k
  have hmass : (∑ n ∈ S, b n) = 1 :=
    (Rate.endpoint_sum he).symm.trans (by norm_num)
  have hpoly (z : ℝ) : ((1-z)/2)^k = ∑ n ∈ S, b n * (-1:ℝ)^n * legendre n z := by
    have h := he (-z)
    simpa only [sub_eq_add_neg,legendre_neg,mul_assoc] using h
  have hproj (n : ℕ) : SeedMoment.moment n k =
      ∑ j ∈ S, b j * (-1:ℝ)^j * Rate.pair (legendre j) (legendre n) :=
    Rate.pair_expansion hpoly (continuous_legendre n).continuousOn
  have hmem (n : ℕ) (hn : n ∈ S) : monomialWeight k n = b n * (-1:ℝ)^n := by
    have h : SeedMoment.moment n k =
        b n * (-1:ℝ)^n * Rate.pair (legendre n) (legendre n) :=
      (hproj n).trans (Finset.sum_eq_single_of_mem n hn
        (fun j _ hj ↦ by rw [pair_offdiag hj,mul_zero]))
    rw [monomialWeight,h,pair_diag]
    have hd : 0 < 2 * (n:ℝ) + 1 := by positivity
    field_simp
    <;> ring
  have hzero (n : ℕ) (hn : n ∉ S) : monomialWeight k n = 0 := by
    have hz (j : ℕ) (hj : j ∈ S) : j ≠ n := by
      intro h
      exact hn (h ▸ hj)
    have hm : SeedMoment.moment n k = 0 := by
      rw [hproj]
      exact sum_eq_zero fun j hj ↦ by rw [pair_offdiag (hz j hj),mul_zero]
    rw [monomialWeight,hm,mul_zero]
  constructor
  · intro z
    have hsum : (∑ n ∈ S, monomialWeight k n * legendre n z) = ((1-z)/2)^k := by
      rw [hpoly]
      exact sum_congr rfl fun n hn ↦ by rw [hmem n hn]
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hzero n hn,zero_mul]
  · have hsum : (∑ n ∈ S, |monomialWeight k n|) = 1 := by
      refine (sum_congr rfl (g := b) ?_).trans hmass
      intro n hn
      rw [hmem n hn,abs_mul,abs_of_nonneg (hb n hn),abs_pow,abs_neg,abs_one,one_pow,mul_one]
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hzero n hn,abs_zero]

/-- The coefficient includes the multiplicity missing in the half-pairing. -/
def weight (a : ℝ) (n : ℕ) : ℝ := (2*(n:ℝ)+1) * (∑' i, SeedSquare.term n a i)^2

theorem weight_nonneg (a : ℝ) (n : ℕ) : 0 ≤ weight a n := by
  unfold weight
  positivity

theorem hasSum_weight (a : ℝ) (n : ℕ) :
    HasSum (fun k ↦ coeff a k * monomialWeight k n) (weight a n) := by
  refine ((hasSum_moment n a).mul_left (2*(n:ℝ)+1)).congr_fun fun k ↦ ?_
  unfold monomialWeight
  ring

/-- Absolute summability of the two-index majorant before swapping indices. -/
theorem summable_majorant (a : ℝ) :
    Summable (fun p : ℕ × ℕ ↦ |coeff a p.1| * |monomialWeight p.1 p.2|) := by
  have hrow (k : ℕ) : HasSum (fun n ↦ |coeff a k| * |monomialWeight k n|) |coeff a k| := by
    simpa only [mul_one] using (monomial_expansion k).2.mul_left |coeff a k|
  refine (summable_prod_of_nonneg
    (f := fun p : ℕ × ℕ ↦ |coeff a p.1| * |monomialWeight p.1 p.2|)
    (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr
    ⟨fun k ↦ (hrow k).summable,?_⟩
  exact (coeff_abs_summable a).congr fun k ↦ (hrow k).tsum_eq.symm

/-- Equal-radius addition formula with an arbitrary real frequency and
the coincident endpoint. Only the standard Atlas Legendre functions occur. -/
theorem addition (a : ℝ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    HasSum (fun n ↦ weight a n * legendre n z)
      (Real.sinc (2*a*Real.sqrt ((1-z)/2))) := by
  let f := fun k n ↦ coeff a k * monomialWeight k n * legendre n z
  have hs : Summable (Function.uncurry f) := by
    apply Summable.of_abs
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ?_ (summable_majorant a)
    intro p
    dsimp only [Function.uncurry,f]
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) (abs_legendre_le_one _ hz)
  have hrow (k : ℕ) : (∑' n, f k n) = coeff a k * ((1-z)/2)^k := by
    have h : HasSum (f k) (coeff a k * ((1-z)/2)^k) :=
      (((monomial_expansion k).1 z).mul_left (coeff a k)).congr_fun
        (fun _ ↦ mul_assoc _ _ _)
    exact h.tsum_eq
  have hcol (n : ℕ) : (∑' k, f k n) = weight a n * legendre n z :=
    ((hasSum_weight a n).mul_right (legendre n z)).tsum_eq
  have hc : Summable (fun n ↦ ∑' k, f k n) := hs.prod_symm.prod
  apply (hc.congr hcol).hasSum_iff.mpr
  calc
    _ = ∑' n, ∑' k, f k n := tsum_congr fun n ↦ (hcol n).symm
    _ = ∑' k, ∑' n, f k n := hs.tsum_comm
    _ = ∑' k, coeff a k * ((1-z)/2)^k := tsum_congr hrow
    _ = _ := (angular_series a hz).tsum_eq

theorem mass_one (a : ℝ) : HasSum (weight a) 1 := by
  simpa only [Rate.legendre_at_one,mul_one,sub_self,zero_div,Real.sqrt_zero,mul_zero,
    Real.sinc_zero] using addition a (z := 1) (by norm_num)

/-- The actual positive partial sums, truncated in spin. -/
def spinSum (a : ℝ) (N : ℕ) (z : ℝ) := ∑ n ∈ range N, weight a n * legendre n z

theorem partial_positive (a : ℝ) (N : ℕ) : Rate.PosExpansion (spinSum a N) :=
  ⟨range N, weight a, fun n _ ↦ weight_nonneg a n, fun _ ↦ rfl⟩

private theorem sum_bound (a : ℝ) (N k : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    |∑ n ∈ range N, weight a (n+k) * legendre (n+k) z| ≤ ∑ n ∈ range N, weight a (n+k) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg (weight_nonneg a _)]
  exact mul_le_of_le_one_right (weight_nonneg _ _) (abs_legendre_le_one _ hz)

theorem partial_bound (a : ℝ) (N : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    |spinSum a N z| ≤ 1 := by
  have h : (∑ n ∈ range N, weight a n) ≤ 1 := by
    rw [← (mass_one a).tsum_eq]
    exact (mass_one a).summable.sum_le_tsum _ (fun n _ ↦ weight_nonneg a n)
  exact (sum_bound a N 0 hz).trans h

/-- The omitted endpoint mass controls the error at every angle. -/
theorem partial_error (a : ℝ) (N : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    |spinSum a N z - Real.sinc (2*a*Real.sqrt ((1-z)/2))| ≤
      1 - ∑ n ∈ range N, weight a n := by
  have ht := (hasSum_nat_add_iff' N).mpr (addition a hz)
  have hm := (hasSum_nat_add_iff' N).mpr (mass_one a)
  rw [abs_sub_comm]
  exact le_of_tendsto_of_tendsto' ht.tendsto_sum_nat.abs hm.tendsto_sum_nat
    fun k ↦ sum_bound a k N hz

theorem uniform (a : ℝ) :
    TendstoUniformlyOn (spinSum a) (fun z ↦ Real.sinc (2*a*Real.sqrt ((1-z)/2)))
      atTop (Icc (-1:ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hm := (tendsto_const_nhds (x := (1:ℝ))).sub (mass_one a).tendsto_sum_nat
  rw [sub_self] at hm
  filter_upwards [hm.eventually (gt_mem_nhds hε)] with N hN z hz
  rw [dist_comm,Real.dist_eq]
  exact (partial_error a N hz).trans_lt hN

theorem posLimit (a : ℝ) :
    Rate.PosLimit 1 (fun z ↦ Real.sinc (2*a*Real.sqrt ((1-z)/2))) :=
  ⟨zero_le_one,spinSum a,partial_positive a,fun N _ hz ↦ partial_bound a N hz,
    fun _ hz ↦ (uniform a).tendsto_at hz⟩

end Froissart.SeedSinc
