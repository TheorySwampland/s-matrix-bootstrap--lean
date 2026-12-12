module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.Binomial
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real square coefficients of the spherical sinc expansion

The finite Cauchy product reduces to Chu–Vandermonde at two equal
half-integers. Absolute convergence then gives the real square directly,
including at a = 0. The Legendre projection is a separate step.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace Froissart.SeedSquare

def b (n : ℕ) : ℝ := (n.factorial : ℝ) / (2*n+1).factorial

def term (n : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ)^i * (2*a)^n * a^(2*i) * b (n+i) / i.factorial

theorem b_nonneg (n : ℕ) : 0 ≤ b n := by unfold b; positivity

theorem b_le_one (n : ℕ) : b n ≤ 1 := by
  have h : 0 < ((2*n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2*n+1)
  rw [b,div_le_one h]
  exact_mod_cast Nat.factorial_le (show n ≤ 2*n+1 by omega)

theorem b_step (k : ℕ) : b k = b (k+1) * 4 * ((k : ℝ)+3/2) := by
  have h : 0 < ((2*k+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2*k+1)
  unfold b
  rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,
    Nat.factorial_succ (2*k+1+1),Nat.factorial_succ (2*k+1),Nat.factorial_succ k]
  push_cast
  field_simp
  <;> ring

/-- Move j places towards the common top index without dividing by the input. -/
theorem b_desc (k j : ℕ) :
    b k = b (k+j) * 4^j * (descPochhammer ℤ j).smeval (((k+j : ℕ) : ℝ)+1/2) := by
  induction j generalizing k with
  | zero => simp [descPochhammer_zero,smeval_one]
  | succ j ih =>
    rw [b_step k,ih (k+1),show k+1+j = k+(j+1) by omega,
      descPochhammer_succ_right,smeval_mul,smeval_sub,smeval_X,smeval_natCast,
      pow_one,pow_zero,nsmul_one,pow_succ]
    push_cast
    ring

theorem b_choose (k j : ℕ) :
    b k = b (k+j) * 4^j * (j.factorial * Ring.choose (((k+j : ℕ) : ℝ)+1/2) j) := by
  rw [b_desc k j,Ring.descPochhammer_eq_factorial_smul_choose,nsmul_eq_mul]

private theorem double_pow (a : ℝ) (i : ℕ) :
    (2*a)^(2*i) = 4^i * a^(2*i) := by
  rw [mul_pow,pow_mul (2 : ℝ) 2 i,show (2 : ℝ)^2 = 4 by ring]

private theorem term_mul (n i j : ℕ) (a : ℝ) :
    term n a i * term n a j =
      (-1 : ℝ)^(i+j) * (2*a)^(2*(n+(i+j))) * b (n+(i+j))^2 *
        (Ring.choose (((n+(i+j) : ℕ) : ℝ)+1/2) i *
          Ring.choose (((n+(i+j) : ℕ) : ℝ)+1/2) j) := by
  have hi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  unfold term
  rw [b_choose (n+i) j,b_choose (n+j) i,
    show n+i+j = n+(i+j) by omega,show n+j+i = n+(i+j) by omega,
    pow_add (-1 : ℝ) i j,show 2*(n+(i+j)) = n+n+(2*i+2*j) by omega,
    pow_add (2*a) (n+n) (2*i+2*j),pow_add (2*a) n n,pow_add (2*a) (2*i) (2*j),
    double_pow a i,double_pow a j]
  field_simp
  <;> ring

/-- The exact m-th antidiagonal of the product of two real series. -/
theorem convolution (n m : ℕ) (a : ℝ) :
    (∑ ij ∈ Finset.antidiagonal m, term n a ij.1 * term n a ij.2) =
      (-1 : ℝ)^m * (2*a)^(2*(n+m)) / (2*(n+m)+1).factorial *
        (((n+m).factorial : ℝ)^2 / ((m.factorial : ℝ)*(2*n+m+1).factorial)) := by
  let r : ℝ := ((n+m : ℕ) : ℝ) + 1/2
  let prefactor := (-1 : ℝ)^m * (2*a)^(2*(n+m)) * b (n+m)^2
  calc
    _ = prefactor * ∑ ij ∈ Finset.antidiagonal m, Ring.choose r ij.1 * Ring.choose r ij.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [term_mul,Finset.mem_antidiagonal.mp hij]
      <;> rfl
    _ = _ := by
      have hr : r+r = ((2*(n+m)+1 : ℕ) : ℝ) := by unfold r; push_cast; ring
      rw [← Ring.add_choose_eq m (Commute.all r r),hr,Ring.choose_natCast,
        Nat.cast_choose ℝ (show m ≤ 2*(n+m)+1 by omega),
        show 2*(n+m)+1-m = 2*n+m+1 by omega]
      unfold prefactor b
      have h (k : ℕ) : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      field_simp [h]
      <;> ring

theorem norm_term_le (n : ℕ) (a : ℝ) (i : ℕ) :
    ‖term n a i‖ ≤ |2*a|^n * ((a^2)^i / i.factorial) := by
  rw [Real.norm_eq_abs,term,abs_div,abs_mul,abs_mul,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,abs_pow,
    pow_mul |a| 2 i,sq_abs,abs_of_nonneg (b_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg i.factorial),← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (b_le_one _)) (Nat.cast_nonneg _)

theorem summable_norm_term (n : ℕ) (a : ℝ) : Summable (fun i => ‖term n a i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le n a)
    ((Real.summable_pow_div_factorial (a^2)).mul_left (|2*a|^n))

theorem summable_term (n : ℕ) (a : ℝ) : Summable (term n a) :=
  (summable_norm_term n a).of_norm

/-- The signed series in the projected coefficient sums to a real square. -/
theorem hasSum_square (n : ℕ) (a : ℝ) :
    HasSum (fun m : ℕ => (-1 : ℝ)^m * (2*a)^(2*(n+m)) / (2*(n+m)+1).factorial *
        (((n+m).factorial : ℝ)^2 / ((m.factorial : ℝ)*(2*n+m+1).factorial)))
      ((∑' i, term n a i)^2) := by
  have hn := summable_norm_term n a
  have hs := summable_term n a
  have ht := summable_sum_mul_antidiagonal_of_summable_norm' hn hs hn hs
  rw [sq (∑' i, term n a i),tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn hn]
  simpa only [convolution] using ht.hasSum

end Froissart.SeedSquare
