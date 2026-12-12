module

public import Froissart.SeedSector
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum the outer expansion of the direct term

The real variable x is h - 8. The exponentials involving x and the
constant offset b must be combined before taking a positive expansion.
-/

@[expose] public section

noncomputable section

open Set

namespace Froissart.SeedSector

open Rate

def combination (P : ℕ → ℝ → ℝ) (d b : ℝ) (x : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  row P d b anchor n u + (x u : ℂ) * row P d b 1 n u

def power (d : ℝ) (x : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (d * x u / 2) ^ n / (n.factorial : ℝ)

def term (P : ℕ → ℝ → ℝ) (d b : ℝ) (x : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  (power d x n u : ℂ) * combination P d b x n u

def outer (P : ℕ → ℝ → ℝ) (d b : ℝ) (x : ℝ → ℝ) (u : ℝ) : ℂ :=
  ∑' n : ℕ, term P d b x n u

def prefactor (d b y : ℝ) : ℝ := Real.exp (4 + (1 - d * b) * (y / 2))

/-- The direct summand before multiplication by i and the damping factor. -/
def direct (P : ℕ → ℝ → ℝ) (d b : ℝ) (x : ℝ → ℝ) (u : ℝ) : ℂ :=
  (prefactor d b (x u) : ℂ) * outer P d b x u

def major (B X : ℝ) : ℝ := 300000 * B * (1 + X)

def cost (B X d b : ℝ) : ℝ := prefactor d b X * (Real.exp (d * X) * major B X)

variable {P : ℕ → ℝ → ℝ} {B X d b u : ℝ} {x : ℝ → ℝ}

theorem Modes.combination_sector (h : Modes P B) (hs : Small d b) (hx : PosLimit X x)
    (n : ℕ) : Sector (((n : ℝ) + 1) * major B X) (combination P d b x n) := by
  have hp := h.row_sector hs (A := anchor) (Or.inr rfl) n
  have hq := (h.row_sector hs (A := 1) (Or.inl rfl) n).mul hx
  exact (hp.add hq).mono (le_of_eq (by unfold major; ring))

theorem Small.power_positive (hs : Small d b) (hx : PosLimit X x) (n : ℕ) :
    PosLimit ((d * X / 2) ^ n / (n.factorial : ℝ)) (power d x n) :=
  ((((PosLimit.const hs.nonneg).mul hx).div_const
    (by norm_num : (0 : ℝ) ≤ 2)).pow n).div_const (by positivity)

/-- The extra factor n+1 in the row bound is absorbed by 2^n.
The resulting bound is an ordinary exponential series. -/
theorem Modes.term_sector (h : Modes P B) (hs : Small d b) (hx : PosLimit X x) (n : ℕ) :
    Sector ((d * X) ^ n / (n.factorial : ℝ) * major B X) (term P d b x n) := by
  have hd := hs.nonneg
  have hX := hx.1
  have hB := h.nonneg
  have hM : 0 ≤ major B X := by unfold major; positivity
  refine ((h.combination_sector hs hx n).mul (hs.power_positive hx n)).mono ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (succ_le_pow_two n) hM) (by positivity)).trans_eq ?_
  rw [div_pow]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  field_simp
  <;> ring

theorem major_sum (B X d : ℝ) :
    HasSum (fun n : ℕ => (d * X) ^ n / (n.factorial : ℝ) * major B X)
      (Real.exp (d * X) * major B X) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (d * X)).mul_right (major B X)

theorem Modes.term_summable (h : Modes P B) (hs : Small d b) (hx : PosLimit X x)
    (hu : u ∈ Icc (-1 : ℝ) 1) : Summable (fun n => term P d b x n u) :=
  Sector.summable (h.term_sector hs hx) (major_sum B X d).summable hu

theorem Modes.outer_sector (h : Modes P B) (hs : Small d b) (hx : PosLimit X x) :
    Sector (Real.exp (d * X) * major B X) (outer P d b x) :=
  Sector.tsum (h.term_sector hs hx) (major_sum B X d)

theorem Small.prefactor_positive (hs : Small d b) (hx : PosLimit X x) :
    PosLimit (prefactor d b X) (fun u => prefactor d b (x u)) :=
  ((PosLimit.const (by norm_num : (0 : ℝ) ≤ 4)).add
    ((PosLimit.const (sub_nonneg.mpr hs.product)).mul
      (hx.div_const (by norm_num : (0 : ℝ) ≤ 2)))).exp

theorem Modes.direct_sector (h : Modes P B) (hs : Small d b) (hx : PosLimit X x) :
    Sector (cost B X d b) (direct P d b x) :=
  (h.outer_sector hs hx).mul (hs.prefactor_positive hx)

/-- The orientation for the absorptive sector after multiplication by i. -/
structure Absorptive (C : ℝ) (F : ℝ → ℂ) : Prop where
  imag : PosLimit C (fun u => (F u).im)
  plus : PosLimit C (fun u => 100 * (F u).im + (F u).re)
  minus : PosLimit C (fun u => 100 * (F u).im - (F u).re)

theorem Sector.rotate {F : ℝ → ℂ} (h : Sector B F) :
    Absorptive B (fun u => Complex.I * F u) := by
  refine ⟨h.real.congr ?_, h.minus.congr ?_, h.plus.congr ?_⟩ <;> intro u _ <;>
    simp only [Complex.I_mul_re, Complex.I_mul_im] <;> ring

theorem Modes.absorptive {β : ℝ → ℝ} {Y : ℝ} (h : Modes P B) (hs : Small d b)
    (hx : PosLimit X x) (hβ : PosLimit Y β) :
    Absorptive (Y * cost B X d b) (fun u => Complex.I * ((β u : ℂ) * direct P d b x u)) :=
  ((h.direct_sector hs hx).mul hβ).rotate

end Froissart.SeedSector
