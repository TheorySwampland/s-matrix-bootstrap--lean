module

public import Froissart.SeedSectorFormula
public import Froissart.SeedLevy
public import Froissart.SeedTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Instantiate the angular bounds with the shifted Lévy transform

The exact mass bound is uniform in n since √a ≥ 1. The comparison with
coefficient (n+m)/n therefore gives the required linear bound even for
the enlarged coefficient m+1. The constant power is set to zero directly.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.SeedSector

open SeedSheet SeedTrajectory

variable {k u r X : ℝ} {n : ℕ} {x : ℝ → ℝ}

def mode (k : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if n = 0 then 0 else SeedLevy.D a n k u

theorem mode_pos_index (k : ℝ) (hn : 1 ≤ n) : mode k n = SeedLevy.D a n k := by
  funext u
  rw [mode, if_neg (Nat.ne_of_gt hn)]

theorem mass_unit (hn : 1 ≤ n) : SeedLevy.mass a n ≤ 1 := by
  have ha : 1 ≤ √a := Real.one_le_sqrt.mpr (by linarith only [a_ge])
  have h₀ : 0 ≤ (n : ℝ) := by positivity
  have h₁ : (n : ℝ) / √a ≤ Real.exp ((n : ℝ) * √a) :=
    (div_le_self h₀ ha).trans ((le_mul_of_one_le_right h₀ ha).trans
      (by linarith only [Real.add_one_le_exp ((n : ℝ) * √a)]))
  rw [SeedLevy.mass_eq a_pos hn, neg_mul, Real.exp_neg, inv_mul_eq_div]
  exact (div_le_one (Real.exp_pos _)).mpr h₁

theorem mode_positive (k : ℝ) (n : ℕ) : Rate.PosLimit (1 * (n : ℝ)) (mode k n) := by
  cases n with
  | zero =>
    rw [show mode k 0 = fun _ => 0 by funext u; simp [mode], Nat.cast_zero, mul_zero]
    exact Rate.PosLimit.const le_rfl
  | succ n =>
    have hn : 1 ≤ n + 1 := Nat.succ_pos n
    rw [mode_pos_index k hn, one_mul]
    exact (SeedLevy.posLimit a_pos hn k).mono
      ((mass_unit hn).trans (by exact_mod_cast hn))

theorem mode_dominated (k : ℝ) (n m : ℕ) (hn : 1 ≤ n) :
    Rate.PosLimit (2 * ((n : ℝ) + m + 1) * 1)
      (fun u => ((m : ℝ) + 1) * mode k n u - mode k (n + m) u) := by
  have hh : n ≤ n + m := Nat.le_add_right n m
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 0 ≤ (m : ℝ) := by positivity
  have hr : ((n + m : ℕ) : ℝ) / n ≤ (m : ℝ) + 1 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hn'), Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_right hn' hm']
  have p := (Rate.PosLimit.const (sub_nonneg.mpr hr)).mul (SeedLevy.posLimit a_pos hn k)
  have q := SeedLevy.posLimit_sub a_pos hn hh k
  rw [mode_pos_index k hn, mode_pos_index k (hn.trans hh)]
  refine ((p.add q).congr (g := fun u => ((m : ℝ) + 1) * SeedLevy.D a n k u -
    SeedLevy.D a (n + m) k u) (fun _ _ => by ring)).mono ?_
  have h₂ := (SeedLevy.posLimit a_pos (hn.trans hh) k).1
  have h₃ := mul_le_mul_of_nonneg_left (mass_unit hn) (show 0 ≤ (m : ℝ) + 1 by positivity)
  linarith only [h₂, h₃, hn', hm']

theorem mode_data (k : ℝ) : Modes (mode k) 1 :=
  ⟨fun _ _ => by simp [mode], mode_positive k, mode_dominated k⟩

def point (k u : ℝ) : ℂ := SeedLevy.iw (SeedLevy.frequency k u)

theorem mode_quotient (hk : 0 < k) (hu : u < 1) (n : ℕ) :
    (mode k n u : ℂ) =
      (SeedLevy.W a (point k u) ^ n - SeedLevy.W a (-point k u) ^ n) / point k u := by
  cases n with
  | zero => simp [mode]
  | succ n =>
    rw [mode_pos_index k (Nat.succ_pos n)]
    exact SeedLevy.D_eq a_pos (Nat.succ_pos n) hk hu

theorem W_base : SeedLevy.W a 0 = (base : ℂ) := by
  simpa only [pow_one, Nat.cast_one, neg_one_mul, base] using SeedLevy.W_pow_zero a_pos.le 1

/-- Twice the derivative of W at zero. -/
def slope₀ : ℂ := (base : ℂ) / (√a : ℂ)

theorem mode_diagonal (k : ℝ) (n : ℕ) :
    (mode k n 1 : ℂ) = slope₀ * delta n base := by
  cases n with
  | zero => simp [mode, delta]
  | succ n =>
    have hn : 1 ≤ n + 1 := Nat.succ_pos n
    rw [mode_pos_index k hn, SeedLevy.D_forward, SeedLevy.mass_eq a_pos hn,
      Complex.ofReal_mul, ← SeedLevy.W_pow_zero a_pos.le, W_base, Complex.ofReal_div,
      Complex.ofReal_natCast, delta, slope₀]
    rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem small_parameter (hr : r ∈ Icc (1 : ℝ) 2) : Small (r * g) base :=
  Small.of_parameters ⟨g_pos.le, le_rfl⟩ hr ⟨base_pos.le,base_le⟩

/-- The same power expansion supplies both the physical divided difference
and the exact value at coincidence. -/
theorem levy_sector (hk : 0 < k) (hr : r ∈ Icc (1 : ℝ) 2) (hx : Rate.PosLimit X x) :
    Sector (cost 1 X (r * g) base) (fun u =>
      if u = 1 then diagonal (r * g) (x u) slope₀ else
        quotient (r * g) base (x u) (SeedLevy.W a (point k u))
          (SeedLevy.W a (-point k u)) (point k u)) :=
  (mode_data k).formula_sector (small_parameter hr) hx
    (fun u => SeedLevy.W a (point k u)) (fun u => SeedLevy.W a (-point k u))
    (point k) slope₀ (fun _ hu => mode_quotient hk hu.2) (mode_diagonal k)

end Froissart.SeedSector
