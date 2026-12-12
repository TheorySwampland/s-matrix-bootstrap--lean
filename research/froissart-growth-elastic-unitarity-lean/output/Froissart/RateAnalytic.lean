module

public import Froissart.RateFilter
public import Froissart.BoundarySeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay of a matched conformal row

This part uses only the algebraic equation of the small root. It therefore
works on the contour and the reflected far side of the real heavy interval,
independently of the construction of the branch and its bank regularity.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- Small root of the scaled Joukowski equation, including its boundary. -/
structure SmallRoot (z w : ℂ) : Prop where
  unit : ‖w‖ ≤ 1
  eq : (d : ℂ) * (1 + w ^ 2) = 2 * ((c : ℂ) - z) * w

variable {z w : ℂ} {t x y : ℝ}

/-- The chart is continuous at both heavy endpoints. It uses the same
bank orientation as the background square roots. -/
def conformal (e : Bool) (z : ℂ) : ℂ := Background.smallRoot (c+d) (c-d) e z

theorem conformal_block : SlitBlock 0 (conformal false) conformal :=
  Background.smallRoot_block (by norm_num [c,d]) (by norm_num [c,d])

theorem conformal_root {e : Bool} (hz : OnSide e z) : SmallRoot z (conformal e z) := by
  have h : 1 ≤ (c+d) - (c-d) := by norm_num [c,d]
  refine ⟨Background.smallRoot_norm h hz, ?_⟩
  let A := Background.root (c+d) e z
  let B := Background.root (c-d) e z
  have hA : A ^ 2 = (c:ℂ) + d - z := by unfold A; rw [Background.root_sq, Complex.ofReal_add]
  have hB : B ^ 2 = (c:ℂ) - d - z := by unfold B; rw [Background.root_sq, Complex.ofReal_sub]
  have hsum : A + B ≠ 0 := Background.root_sum_ne_zero h e z
  change (d : ℂ) * (1 + ((A-B)/(A+B)) ^ 2) = 2 * ((c : ℂ) - z) * ((A-B)/(A+B))
  field_simp
  linear_combination 2 * ((d : ℂ) - c + z) * hA + 2 * ((d : ℂ) + c - z) * hB

/-- Uniqueness only needs the disk constraint on one root and strict
interiority of the other. In particular it works without an argument choice. -/
theorem SmallRoot.unique (hw : SmallRoot z w) {u : ℂ}
    (hu : ‖u‖ < 1) (he : (d : ℂ) * (1 + u ^ 2) = 2 * ((c : ℂ) - z) * u) : w = u := by
  have hd : (d : ℂ) ≠ 0 := by norm_num [d]
  have hne : 1 - w * u ≠ 0 := by
    intro h
    have hlt : ‖w*u‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg u) hw.unit).trans_lt hu
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have h : (d : ℂ) * ((w-u) * (1-w*u)) = 0 := by
    linear_combination w * he - u * hw.eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)).resolve_right hne)

theorem conformal_real (e : Bool) (ht : t < c-d) : conformal e t = (r t : ℂ) := by
  refine (conformal_root (z := (t : ℂ)) (e := e) (by cases e <;> simp [OnSide])).unique ?_ ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (r_pos _).le]
    exact r_lt_one ht
  · have h := congrArg Complex.ofReal (r_equation ht.le)
    push_cast at h
    rw [mul_add, mul_one]
    exact h

theorem SmallRoot.norm_basic (hw : SmallRoot z w) :
    2 * ‖(c : ℂ) - z‖ * ‖w‖ ≤ d * (1 + ‖w‖ ^ 2) := by
  have hd : 0 < d := by norm_num [d]
  have h := congrArg norm hw.eq
  simp only [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hd.le] at h
  rw [← h]
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact (norm_add_le (1 : ℂ) (w ^ 2)).trans_eq
    (congrArg₂ (· + ·) (show ‖(1:ℂ)‖ = 1 from norm_one) (Complex.norm_pow w 2))

theorem SmallRoot.spatial_bound (hw : SmallRoot z w) : (1 + ‖z‖) * ‖w‖ ≤ 21 := by
  have hc : 0 < c := by norm_num [c]
  have hl : ‖z‖ ≤ ‖(c : ℂ) - z‖ + c := by
    have h := norm_sub_le (c : ℂ) ((c : ℂ) - z)
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg hc.le, add_comm] at h
    exact h
  have hq := pow_le_one₀ (norm_nonneg w) hw.unit (n := 2)
  have hb := hw.norm_basic
  unfold d at hb
  have h' := mul_le_mul_of_nonneg_right hl (norm_nonneg w)
  have h'' := mul_le_mul_of_nonneg_left hw.unit hc.le
  unfold c at h' h'' hb
  linarith only [hw.unit, hq, hb, h', h'']

theorem SmallRoot.cap_bound (hw : SmallRoot z w) (ht : t < c - d)
    (hz : z.re ≤ t ∨ 2 * c - t ≤ z.re) : ‖w‖ ≤ r t := by
  have hp := r_pos t
  have hd : 0 < d := by norm_num [d]
  have hc : c - t ≤ ‖(c : ℂ) - z‖ := by
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re]
    rcases hz with hz | hz
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  have hb : 2 * (c - t) * ‖w‖ ≤ d * (1 + ‖w‖ ^ 2) := by
    apply le_trans _ hw.norm_basic
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
      (norm_nonneg _)
  by_contra! h
  have h₁ := sub_pos.mpr ((mul_le_of_le_one_right hp.le hw.unit).trans_lt (r_lt_one ht))
  have h₂ := mul_pos (mul_pos hd (sub_pos.mpr h)) h₁
  linarith only [h₂, mul_le_mul_of_nonneg_right hb hp.le,
    congrArg (· * ‖w‖) (r_equation ht.le)]

/-- The complex kernel in the root variable. -/
def complexTail (n : ℕ) (x : ℝ) (w : ℂ) : ℂ :=
  ((2 / d / ((r x)⁻¹ - r x) : ℝ) : ℂ) *
    ((w / r x) ^ (n + 1) / (1 - w / r x) - (w * r x) ^ (n + 1) / (1 - w * r x))

theorem complexTail_real (n : ℕ) (x t : ℝ) :
    complexTail n x (r t) = (tail n x t : ℂ) := by
  unfold complexTail tail
  push_cast; rfl

/-- Truncation-independent constants, valid for all real caps in `[0, 2]`. -/
def geometricGap : ℝ := 1 - r 2 / r 4

def geometricCost : ℝ := 2 / d / (1 - r 18) * (2 / geometricGap)

theorem geometricGap_pos : 0 < geometricGap := by
  apply sub_pos.mpr
  rw [div_lt_one (r_pos _)]
  exact r_strictMono (by norm_num [c, d]) (by norm_num [c, d]) (by norm_num)

theorem geometricCost_pos : 0 < geometricCost := by
  have hd : 0 < d := by norm_num [d]
  have hr : 0 < 1 - r 18 := sub_pos.mpr (r_lt_one (by norm_num [c, d]))
  have hg := geometricGap_pos
  unfold geometricCost
  positivity

theorem r_light_bounds (hx : x ∈ Icc 4 18) : r 4 ≤ r x ∧ r x ≤ r 18 :=
  ⟨r_strictMono.monotoneOn (by norm_num [c,d]) (light_support hx).2 hx.1,
    r_strictMono.monotoneOn (light_support hx).2 (by norm_num [c,d]) hx.2⟩

theorem complexTail_norm (n : ℕ) (hx : x ∈ Icc 4 18) (hw : ‖w‖ ≤ r 2) :
    ‖complexTail n x w‖ ≤ geometricCost * (‖w‖ / r x) ^ (n + 1) := by
  let q := ‖w‖ / r x
  have hd : 0 < d := by norm_num [d]
  have hr := r_pos x
  have hr' := r_lt_one (light_support hx).2
  have hinv : 1 < (r x)⁻¹ := (one_lt_inv₀ hr).mpr hr'
  have hden : 0 < (r x)⁻¹ - r x := sub_pos.mpr (hr'.trans hinv)
  have hgap := geometricGap_pos
  have hq : q ≤ r 2 / r 4 :=
    div_le_div₀ (r_pos 2).le hw (r_pos 4) (r_light_bounds hx).1
  have he (v : ℂ) (hv : ‖v‖ ≤ q) :
      ‖v ^ (n + 1) / (1 - v)‖ ≤ q ^ (n + 1) / geometricGap := by
    have h₁ : geometricGap ≤ ‖1 - v‖ := by
      apply le_trans _ (norm_sub_norm_le (1 : ℂ) v)
      rw [norm_one]
      exact sub_le_sub_left (hv.trans hq) _
    rw [norm_div, norm_pow]
    exact div_le_div₀ (pow_nonneg ((norm_nonneg _).trans hv) _)
      (pow_le_pow_left₀ (norm_nonneg _) hv _) hgap h₁
  have h₁ : ‖w / (r x : ℂ)‖ ≤ q := by
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, q, le_refl]
  have h₂ : ‖w * (r x : ℂ)‖ ≤ q := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    unfold q
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hr'.trans hinv).le (norm_nonneg _)
  have h₃ : 2 / d / ((r x)⁻¹ - r x) ≤ 2 / d / (1 - r 18) :=
    div_le_div_of_nonneg_left (by positivity)
      (sub_pos.mpr (r_lt_one (by norm_num [c,d]))) (sub_le_sub hinv.le (r_light_bounds hx).2)
  rw [complexTail, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2 / d / (1 - r 18) * (q ^ (n+1) / geometricGap + q ^ (n+1) / geometricGap) :=
      mul_le_mul h₃ ((norm_sub_le _ _).trans (add_le_add (he _ h₁) (he _ h₂)))
        (norm_nonneg _) (by have := sub_pos.mpr (r_lt_one (t := 18) (by norm_num [c,d])); positivity)
    _ = _ := by unfold geometricCost q; ring

/-- A variable integer degree controls both energy growth and transfer decay. -/
theorem matched_power {m n : ℕ} (hw : SmallRoot z w)
    (ht : t ∈ Icc 0 2) (hz : z.re ≤ t ∨ 2*c - t ≤ z.re)
    (hx : x ∈ Icc 4 18) (hy : 0 < y)
    (hm : m ≤ n+1) (hn : (m : ℝ) + κ * log y ≤ n + 1) :
    y ^ p x * (1 + ‖z‖) ^ m * (‖w‖ / r x) ^ (n + 1) ≤
      (21 / r 4) ^ m * y ^ p t := by
  have htc := ht.2.trans_lt (show 2 < c - d by norm_num [c, d])
  have hb := hw.cap_bound htc hz
  have hp := r_pos x
  have hq := div_pos (r_pos t) hp
  have hl : r t / r x ≤ 1 := (div_le_one hp).mpr
    (r_strictMono.monotoneOn htc (light_support hx).2 (by linarith [ht.2,hx.1]))
  have h₁ : (1 + ‖z‖) * (‖w‖ / r x) ≤ 21 / r 4 := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by norm_num) hw.spatial_bound (r_pos _) (r_light_bounds hx).1
  have h₂ : (‖w‖ / r x) ^ (n + 1 - m) ≤ (r t / r x) ^ (κ * log y) := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb hp.le) _)
    rw [← Real.rpow_natCast, Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_ge hq hl (by linarith)
  have he : y ^ p x * (r t / r x) ^ (κ * log y) = y ^ p t := by
    rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hy,
      ← Real.exp_add, log_ratio]
    congr 1
    unfold p
    ring
  calc
    _ = y ^ p x * (((1 + ‖z‖) * (‖w‖ / r x)) ^ m * (‖w‖ / r x) ^ (n+1-m)) := by
      rw [mul_pow, mul_assoc ((1 + ‖z‖) ^ m), ← pow_add, Nat.add_sub_of_le hm, mul_assoc]
    _ ≤ y ^ p x * ((21 / r 4) ^ m * (r t / r x) ^ (κ * log y)) := by
      have := r_pos 4
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
        h₂ (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [mul_left_comm, he]

theorem matched_complexTail {M u : ℝ} {n m : ℕ} (hw : SmallRoot z w)
    (ht : t ∈ Icc 0 2) (hz : z.re ≤ t ∨ 2*c - t ≤ z.re)
    (hx : x ∈ Icc 4 18) (hy : 0 < y) (hM : 0 ≤ M) (hu : |u| ≤ M * y ^ p x)
    (hm : m ≤ n+1) (hn : (m : ℝ) + κ * log y ≤ n + 1) :
    (1 + ‖z‖) ^ m * ‖(u : ℂ) * complexTail n x w‖ ≤
      geometricCost * (21 / r 4) ^ m * M * y ^ p t := by
  have ht₂ : r t ≤ r 2 := r_strictMono.monotoneOn
    (ht.2.trans_lt (by norm_num [c,d])) (by norm_num [c,d]) ht.2
  have hv := complexTail_norm n hx ((hw.cap_bound
    (ht.2.trans_lt (by norm_num [c,d])) hz).trans ht₂)
  have hc := geometricCost_pos
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (1 + ‖z‖) ^ m * (M * y ^ p x * (geometricCost * (‖w‖ / r x) ^ (n+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu hv (norm_nonneg _) (by positivity)) (by positivity)
    _ = geometricCost * M * (y ^ p x * (1 + ‖z‖) ^ m * (‖w‖ / r x) ^ (n+1)) := by ring
    _ ≤ geometricCost * M * ((21 / r 4) ^ m * y ^ p t) :=
      mul_le_mul_of_nonneg_left (matched_power hw ht hz hx hy hm hn) (by positivity)
    _ = _ := by ring


def complexMix (n : ℕ) (θ x : ℝ) (w : ℂ) : ℂ :=
  ((1 - θ : ℝ) : ℂ) * complexTail n x w + (θ : ℂ) * complexTail (n+1) x w

def complexRow (σ : ℝ → ℝ) (n : ℕ) (θ : ℝ) (w : ℂ) : ℂ :=
  ((1 / π : ℝ) : ℂ) * ∫ x in (4 : ℝ)..18, (σ x : ℂ) * complexMix n θ x w

theorem complexRow_real (σ : ℝ → ℝ) (n : ℕ) (θ t : ℝ) :
    complexRow σ n θ (r t) = (row σ n θ t : ℂ) := by
  rw [complexRow, row, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [complexMix, mix, complexTail_real, Complex.ofReal_mul, Complex.ofReal_add]

theorem complexRow_physical (σ : ℝ → ℝ) (n : ℕ) (θ : ℝ)
    (e : Bool) (ht : t < c-d) :
    complexRow σ n θ (conformal e t) = (row σ n θ t : ℂ) := by
  rw [conformal_real e ht, complexRow_real]

theorem continuousOn_complexTail (n : ℕ) (hw : ‖w‖ ≤ r 2) :
    ContinuousOn (fun x => complexTail n x w) (Icc 4 18) := by
  have h₁ : ContinuousOn r (Icc 4 18) := r_continuousOn.mono fun _ hx => (light_support hx).2
  have h₂ := Complex.continuous_ofReal.comp_continuousOn h₁
  have hu : ContinuousOn (fun x => 2 / d / ((r x)⁻¹ - r x)) (Icc 4 18) := by
    apply continuousOn_const.div ((h₁.inv₀ fun _ _ => (r_pos _).ne').sub h₁)
    intro x hx
    have h := r_lt_one (light_support hx).2
    exact (sub_pos.mpr (h.trans ((one_lt_inv₀ (r_pos x)).mpr h))).ne'
  have hdir : ContinuousOn (fun x => w / (r x : ℂ)) (Icc 4 18) :=
    continuousOn_const.div h₂ fun x _ => Complex.ofReal_ne_zero.mpr (r_pos x).ne'
  have hcross : ContinuousOn (fun x => w * (r x : ℂ)) (Icc 4 18) :=
    continuousOn_const.mul h₂
  have h₃ (v : ℂ) (hv : ‖v‖ < 1) : 1 - v ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hv
    exact lt_irrefl _ hv
  refine (Complex.continuous_ofReal.comp_continuousOn hu).mul
    (((hdir.pow _).div (continuousOn_const.sub hdir) ?_).sub
      ((hcross.pow _).div (continuousOn_const.sub hcross) ?_))
  · intro x hx
    apply h₃
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (r_pos x).le, div_lt_one (r_pos x)]
    exact hw.trans_lt (r_strictMono (by norm_num [c, d]) (light_support hx).2 (by linarith [hx.1]))
  · intro x hx
    apply h₃
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (r_pos x).le]
    exact (mul_le_of_le_one_right (norm_nonneg w) (r_lt_one (light_support hx).2).le).trans_lt
      (hw.trans_lt (r_lt_one (by norm_num [c,d])))

theorem complexRow_integrable {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc 4 18)) (n : ℕ)
    (θ : ℝ) (hw : ‖w‖ ≤ r 2) :
    IntervalIntegrable (fun x => (σ x : ℂ) * complexMix n θ x w) volume 4 18 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  exact (Complex.continuous_ofReal.comp_continuousOn hσ).mul
    ((continuousOn_const.mul (continuousOn_complexTail n hw)).add
      (continuousOn_const.mul (continuousOn_complexTail (n+1) hw)))

/-- Pointwise contour bound with the transfer-dependent power removed exactly. -/
theorem complexRow_bound {σ : ℝ → ℝ} {θ M : ℝ} {n m : ℕ} (hw : SmallRoot z w)
    (ht : t ∈ Icc 0 2) (hz : z.re ≤ t ∨ 2*c - t ≤ z.re)
    (hy : 0 < y) (hM : 0 ≤ M) (hσ : ∀ x ∈ Icc (4 : ℝ) 18, |σ x| ≤ M * y ^ p x)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hm : m ≤ n+1) (hn : (m : ℝ) + κ * log y ≤ n + 1) :
    ‖complexRow σ n θ w‖ ≤
      (14 / π * geometricCost * (21 / r 4) ^ m * M * y ^ p t) / (1 + ‖z‖) ^ m := by
  let U := geometricCost * (21 / r 4) ^ m * M * y ^ p t / (1 + ‖z‖) ^ m
  have hbound (x : ℝ) (hx : x ∈ Icc (4 : ℝ) 18) (k : ℕ) (hk : n ≤ k) :
      ‖(σ x : ℂ) * complexTail k x w‖ ≤ U := by
    unfold U
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact matched_complexTail hw ht hz hx hy hM (hσ x hx) (hm.trans (Nat.succ_le_succ hk))
      (hn.trans (add_le_add (Nat.cast_le.mpr hk) le_rfl))
  have hblend (x : ℝ) (hx : x ∈ Ι (4 : ℝ) 18) :
      ‖(σ x : ℂ) * complexMix n θ x w‖ ≤ U := by
    rw [uIoc_of_le (by norm_num : (4 : ℝ) ≤ 18)] at hx
    have hx' := Ioc_subset_Icc_self hx
    rw [complexMix, mul_add, mul_left_comm (σ x : ℂ) ((1 - θ : ℝ) : ℂ),
      mul_left_comm (σ x : ℂ) (θ : ℂ)]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul (θ : ℂ), Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hθ.2), Real.norm_of_nonneg hθ.1]
    calc
      _ ≤ (1 - θ) * U + θ * U :=
        add_le_add (mul_le_mul_of_nonneg_left (hbound x hx' n le_rfl) (sub_nonneg.mpr hθ.2))
          (mul_le_mul_of_nonneg_left (hbound x hx' (n+1) (Nat.le_succ _)) hθ.1)
      _ = U := by ring
  rw [complexRow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / π)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const hblend) (by positivity))
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 18 - 4)]
  unfold U
  exact le_of_eq (by ring)

end Froissart.Rate
