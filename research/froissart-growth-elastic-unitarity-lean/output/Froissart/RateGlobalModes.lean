module

public import Froissart.RateGlobalMoment
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform size and variation of the entire heavy polynomial

At the current degree and its two neighboring cells the price of summing
the modes and varying the root is at most quadratic in the degree. Even
with the crude count this fits inside a uniform 7/4 energy power.
-/

@[expose] public section

noncomputable section

open Real Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

variable {f : ℝ → ℝ → ℝ} {M y v θ B : ℝ}
    {w u : ℂ} {n k : ℕ} {σ ρ : ℝ → ℝ}

theorem range_bound {g : ℕ → ℂ} (h : ∀ j : ℕ, j < n → ‖g j‖ ≤ B) :
    ‖∑ j ∈ Finset.range n, g j‖ ≤ (n : ℝ) * B := by
  have h' : ‖∑ j ∈ Finset.range n, g j‖ ≤ ∑ _ ∈ Finset.range n, B :=
    norm_sum_le_of_le _ (fun j hj => h j (Finset.mem_range.mp hj))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h'

theorem power_difference (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - u ^ n‖ ≤ (n : ℝ) * ‖w-u‖ := by
  rw [← geom_sum₂_mul]
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he (j : ℕ) (_ : j < n) : ‖w ^ j * u ^ (n-1-j)‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hw) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hu)
  simpa only [mul_one] using range_bound (g := fun j => w ^ j * u ^ (n-1-j)) he

theorem mode_term_bound (hw : ‖w‖ ≤ 1) (hk : |moment σ k| ≤ B) :
    ‖(moment σ k : ℂ) * w ^ (k+1)‖ ≤ B := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)).trans hk

/-- One comparison handles variations of both the real moments and the root. -/
theorem modeMix_compare (hθ : θ ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B)
    (h : ∀ k : ℕ, k ≤ n → ‖(moment σ k : ℂ) * w ^ (k+1) -
      (moment ρ k : ℂ) * u ^ (k+1)‖ ≤ B) :
    dist (modeMix σ n θ w) (modeMix ρ n θ u) ≤ ((n : ℝ) + 1) * B := by
  have hn (m : ℕ) (hm : m ≤ n+1) : ‖modes σ m w - modes ρ m u‖ ≤ ((n : ℝ) + 1) * B := by
    unfold modes
    rw [← Finset.sum_sub_distrib]
    apply le_trans (range_bound (n := m) (B := B) (g := fun k =>
      (moment σ k : ℂ) * w ^ (k+1) - (moment ρ k : ℂ) * u ^ (k+1))
      (fun k hk => h k (Nat.lt_succ_iff.mp (hk.trans_le hm))))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hB
  have he : modeMix σ n θ w - modeMix ρ n θ u =
      ((1-θ : ℝ) : ℂ) * (modes σ n w - modes ρ n u) +
      (θ : ℂ) * (modes σ (n+1) w - modes ρ (n+1) u) := by
    unfold modeMix
    ring
  rw [dist_eq_norm, he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul (θ:ℂ), Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hθ.2), Real.norm_of_nonneg hθ.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hn n n.le_succ) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (hn (n+1) le_rfl) hθ.1)).trans_eq (by ring)

theorem modeMix_affine (σ : ℝ → ℝ) (n : ℕ) (θ : ℝ) (w : ℂ) :
    modeMix σ n θ w = modes σ n w + (θ : ℂ) * ((moment σ n : ℂ) * w ^ (n+1)) := by
  have he : modes σ (n+1) w = modes σ n w + (moment σ n : ℂ) * w ^ (n+1) := by
    simp only [modes, Finset.sum_range_succ]
  rw [modeMix, he, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem modeMix_step (σ : ℝ → ℝ) (n : ℕ) (w : ℂ) :
    modeMix σ n 1 w = modeMix σ (n+1) 0 w := by
  simp [modeMix]

theorem modeMix_weight (hw : ‖w‖ ≤ 1) {a b : ℝ} (hab : a ≤ b)
    (hk : |moment σ k| ≤ B) :
    dist (modeMix σ k b w) (modeMix σ k a w) ≤ B * (b-a) := by
  rw [dist_eq_norm, modeMix_affine, modeMix_affine, add_sub_add_left_eq_sub, ← sub_mul,
    ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hab),
    mul_comm B]
  exact mul_le_mul_of_nonneg_left (mode_term_bound hw hk) (sub_nonneg.mpr hab)

theorem InBudget.count (hy : 1 ≤ y) (hn : InBudget y n) :
    (n : ℝ) + 1 ≤ 9 * y ^ ((1:ℝ)/8) := by
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hy)
    (by norm_num : (0:ℝ) < 1/8)
  have hp := Real.one_le_rpow hy (by norm_num : (0:ℝ) ≤ 1/8)
  unfold InBudget κ at hn
  linarith

theorem InBudget.cost (hy : 1 ≤ y) (hn : InBudget y n) (hB : 0 ≤ B) :
    ((n : ℝ) + 1) * (B * y ^ ((3:ℝ)/2)) ≤ 9 * B * y ^ ((7:ℝ)/4) := by
  have hy' := zero_lt_one.trans_le hy
  calc
    _ ≤ (9 * y ^ ((1:ℝ)/8)) * (B * y ^ ((3:ℝ)/2)) :=
      mul_le_mul_of_nonneg_right (hn.count hy) (by positivity)
    _ = 9 * B * y ^ ((1:ℝ)/8 + 3/2) := by rw [Real.rpow_add hy']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy
      (by norm_num)) (by positivity)

theorem InBudget.cost_sq (hy : 1 ≤ y) (hn : InBudget y n) (hB : 0 ≤ B) :
    ((n : ℝ) + 1) ^ 2 * (B * y ^ ((3:ℝ)/2)) ≤ 81 * B * y ^ ((7:ℝ)/4) := by
  have hy' := zero_lt_one.trans_le hy
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (hn.count hy) 2)
    (by positivity : 0 ≤ B * y ^ ((3 : ℝ)/2)))
  rw [show (7:ℝ)/4 = 1/8 + 1/8 + 3/2 by norm_num,
    Real.rpow_add hy', Real.rpow_add hy']
  exact le_of_eq (by ring)

theorem Deweighted.modeMix_size (h : Deweighted f M) (hy : 1 ≤ y) (hw : ‖w‖ ≤ 1) :
    ‖modeMix (weighted f y) (degree y) (fraction y) w‖ ≤
      9 * momentCost M * y ^ ((7:ℝ)/4) := by
  have hM := momentCost_nonneg h.nonneg
  have hy' := zero_lt_one.trans_le hy
  have hbound (k : ℕ) (hk : k ≤ degree y) : ‖(moment (weighted f y) k : ℂ) * w ^ (k+1) -
      (moment (weighted f y) k : ℂ) * (0:ℂ) ^ (k+1)‖ ≤ momentCost M * y ^ ((3:ℝ)/2) := by
    rw [zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
    exact mode_term_bound hw (h.moment_size hy (inBudget_self hy hk))
  have hzero : modeMix (weighted f y) (degree y) (fraction y) 0 = 0 := by
    simp [modeMix, modes]
  have hh := modeMix_compare (σ := weighted f y) (ρ := weighted f y) (w := w) (u := 0)
    (n := degree y) (fraction_mem hy) (by positivity) hbound
  rw [hzero, dist_zero_right] at hh
  exact hh.trans ((inBudget_self hy le_rfl).cost hy hM)

/-- The energy may cross one knot. Holding the density fixed, the two
subinterval lengths add exactly to κ times the logarithmic increment. -/
theorem Deweighted.modeMix_shift (h : Deweighted f M) (hy : 1 ≤ y) (hv : y ≤ v)
    (hv' : v ≤ 2*y) (hw : ‖w‖ ≤ 1) :
    dist (modeMix (weighted f y) (degree v) (fraction v) w)
      (modeMix (weighted f y) (degree y) (fraction y) w) ≤
      momentCost M * y ^ ((7:ℝ)/4) * log (v/y) ^ chartOrder := by
  let A := momentCost M * y ^ ((3:ℝ)/2)
  let F := fun (k : ℕ) (a : ℝ) => modeMix (weighted f y) k a w
  have hy' := zero_lt_one.trans_le hy
  have hm := momentCost_nonneg h.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hθ := fraction_mem hy
  have hη := fraction_mem (hy.trans hv)
  have hcell (k : ℕ) (hk : k ≤ degree v) (a b : ℝ) (hab : a ≤ b) :
      dist (F k b) (F k a) ≤ A * (b-a) :=
    modeMix_weight hw hab (h.moment_size hy (inBudget_neighbor hy hv hv' hk))
  have hstep := degree_step hy hv hv'
  have hdeg := degree_mono hy' hv
  have hlog := log_ratio_mem hy' hv hv'
  have he : (degree v : ℝ) + fraction v - ((degree y : ℝ) + fraction y) = κ * log (v/y) := by
    rw [degree_fraction, degree_fraction, Real.log_div (hy'.trans_le hv).ne' hy'.ne']
    ring
  have hh : dist (F (degree v) (fraction v)) (F (degree y) (fraction y)) ≤
      A * (κ * log (v/y)) := by
    have hk : 0 ≤ κ := by norm_num [κ]
    have hpos := mul_nonneg hk hlog.1
    rcases eq_or_lt_of_le hdeg with hh | hh
    · rw [hh] at he ⊢
      apply le_trans (hcell (degree v) le_rfl (fraction y) (fraction v) (by linarith))
      exact le_of_eq (by rw [← he]; ring)
    have hvn := Nat.le_antisymm hstep (Nat.succ_le_of_lt hh)
    rw [hvn] at he ⊢
    have hf : F (degree y + 1) 0 = F (degree y) 1 := (modeMix_step _ _ _).symm
    apply (dist_triangle _ (F (degree y + 1) 0) _).trans
    have h₁ := hcell (degree y + 1) hvn.ge _ _ hη.1
    have h₂ := hcell (degree y) hdeg _ _ hθ.2
    rw [← hf] at h₂
    apply (add_le_add h₁ h₂).trans
    rw [← he]
    push_cast
    exact le_of_eq (by ring)
  apply hh.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (3:ℝ)/2 ≤ 7/4)) hm)
    ((mul_le_of_le_one_left hlog.1 (by norm_num [κ] : κ ≤ 1)).trans
      (Real.self_le_rpow_of_le_one hlog.1 hlog.2 (by norm_num [chartOrder])))
    (mul_nonneg (by norm_num [κ]) hlog.1) (by positivity)

theorem Deweighted.modeMix_relative (h : Deweighted f M) (hy : 1 ≤ y) (hv : y ≤ v)
    (hv' : v ≤ 2*y) (hw : ‖w‖ ≤ 1) :
    dist (modeMix (weighted f v) (degree v) (fraction v) w)
      (modeMix (weighted f y) (degree y) (fraction y) w) ≤
      82 * momentCost M * y ^ ((7:ℝ)/4) * log (v/y) ^ chartOrder := by
  have hm := momentCost_nonneg h.nonneg
  have hy' := zero_lt_one.trans_le hy
  have hlog := (log_ratio_mem hy' hv hv').1
  have hn := inBudget_neighbor hy hv hv' (Nat.le_refl (degree v))
  let B := 9 * (momentCost M * y ^ ((3:ℝ)/2)) * log (v/y) ^ chartOrder
  have hB : 0 ≤ B := by unfold B; positivity
  have hb (k : ℕ) (hk : k ≤ degree v) :
      ‖(moment (weighted f v) k : ℂ) * w ^ (k+1) -
        (moment (weighted f y) k : ℂ) * w ^ (k+1)‖ ≤ B := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)).trans
      (h.moment_relative hy hv hv' (inBudget_neighbor hy hv hv' hk))
  have hcomp := modeMix_compare (σ := weighted f v) (ρ := weighted f y) (w := w) (u := w)
    (n := degree v) (fraction_mem (hy.trans hv)) hB hb
  apply (dist_triangle _ (modeMix (weighted f y) (degree v) (fraction v) w) _).trans
  apply (add_le_add hcomp (h.modeMix_shift hy hv hv' hw)).trans
  unfold B
  linarith only [mul_le_mul_of_nonneg_right (hn.cost hy hm)
    (by positivity : 0 ≤ log (v/y) ^ chartOrder)]

theorem Deweighted.modeMix_transfer (h : Deweighted f M) (hy : 1 ≤ y)
    (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    dist (modeMix (weighted f y) (degree y) (fraction y) w)
      (modeMix (weighted f y) (degree y) (fraction y) u) ≤
      81 * momentCost M * y ^ ((7:ℝ)/4) * dist w u := by
  have hm := momentCost_nonneg h.nonneg
  have hy' := zero_lt_one.trans_le hy
  let B := momentCost M * y ^ ((3:ℝ)/2) * (((degree y : ℝ)+1) * ‖w-u‖)
  have hB : 0 ≤ B := by unfold B; positivity
  have hb (k : ℕ) (hk : k ≤ degree y) :
      ‖(moment (weighted f y) k : ℂ) * w ^ (k+1) -
        (moment (weighted f y) k : ℂ) * u ^ (k+1)‖ ≤ B := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcast : ((k+1:ℕ) : ℝ) ≤ (degree y : ℝ) + 1 := by
      rw [Nat.cast_succ]
      exact add_le_add (Nat.cast_le.mpr hk) le_rfl
    exact mul_le_mul (h.moment_size hy (inBudget_self hy hk))
      ((power_difference hw hu (k+1)).trans (mul_le_mul_of_nonneg_right hcast (norm_nonneg _)))
      (norm_nonneg _) (by positivity)
  apply (modeMix_compare (σ := weighted f y) (ρ := weighted f y) (w := w) (u := u)
    (n := degree y) (fraction_mem hy) hB hb).trans
  rw [dist_eq_norm]
  unfold B
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    ((inBudget_self hy le_rfl).cost_sq hy hm) (norm_nonneg _))

end Froissart.Rate
