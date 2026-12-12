module

public import Froissart.KernelCoordinate
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for the rapidity parameters

The only dependence on the unbounded logarithmic energy is through clip z.
The four scalar expressions form one continuously differentiable map on the
closed rectangle [4,35/2] × [0,1]. The logarithmic delay is kept separate.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Kernel

open Profile (X Time)

/-- The prefactor outside the integral after deweighting in physical energy. -/
def outer (x z : ℝ) : ℝ :=
  (2 + √x) / √x / (2 * π) * (4 : ℝ) ^ (Rate.p x) * exp (Rate.p x * offset x z)

structure ParameterBound (A : ℝ) : Prop where
  one : 1 ≤ A
  power : ∀ x : X, Rate.p x ∈ Icc (1 : ℝ) 2
  param : ∀ x x' : X, |Rate.p x - Rate.p x'| + |ratio x - ratio x'| ≤ A * dist x x'
  size : ∀ (x : X) (z : Time), |outer x z| ≤ A
  small : ∀ (x : X) (z : Time), |offset x z| ≤ A
  change : ∀ (x x' : X) (z z' : Time),
    |outer x z - outer x' z'| + |offset x z - offset x' z'| ≤
      A * (dist x x' + dist z z')

private theorem heavy_gap {x : ℝ} (hx : x ∈ Icc (4 : ℝ) (35 / 2)) :
    1 < (Rate.c - x) / Rate.d := by
  apply (one_lt_div (by norm_num [Rate.d] : 0 < Rate.d)).mpr
  unfold Rate.c Rate.d
  linarith [hx.2]

/-- The strict rate margins hold also at both endpoints of the trial window. -/
theorem parameter_power (x : X) : 1001 / 1000 < Rate.p x ∧ Rate.p x < 3 / 2 := by
  have hx := heavy_gap x.property
  have h₄ := heavy_gap (x := 4) (by norm_num)
  have hmono : arcosh ((Rate.c - x.val) / Rate.d) ≤ arcosh ((Rate.c - 4) / Rate.d) :=
    (arcosh_le_arcosh (zero_lt_one.trans hx) (zero_lt_one.trans h₄)).mpr
      (div_le_div_of_nonneg_right (sub_le_sub_left x.property.1 _) (by norm_num [Rate.d]))
  have hφ : Rate.φ 4 ≤ Rate.φ x := by
    rw [Rate.φ_eq 4, Rate.φ_eq x]
    exact sub_le_sub_left hmono _
  have hp : Rate.p 4 ≤ Rate.p x := by
    unfold Rate.p
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hφ (by norm_num [Rate.κ] : 0 ≤ Rate.κ))
  have hmax : x.val ≤ Rate.c - Rate.d := by
    unfold Rate.c Rate.d
    linarith [x.property.2]
  exact ⟨Rate.p_four.trans_le hp, (Rate.p_le_P₀ hmax).trans_lt Rate.P₀_lt⟩

private def parameterBox : Set (ℝ × ℝ) :=
  Icc (4 : ℝ) (35 / 2) ×ˢ Icc (0 : ℝ) 1

private def boxOffset (q : ℝ × ℝ) : ℝ :=
  2 * (log (2 + √(4 + (q.1 - 4) * q.2)) - log (2 + √q.1))

private def boxOuter (q : ℝ × ℝ) : ℝ :=
  (2 + √q.1) / √q.1 / (2 * π) * (4 : ℝ) ^ (Rate.p q.1) *
    exp (Rate.p q.1 * boxOffset q)

private def parameters (q : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((Rate.p q.1, ratio q.1), (boxOuter q, boxOffset q))

private theorem power_smooth :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Rate.p q.1) parameterBox := by
  have ha : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => arcosh ((Rate.c - q.1) / Rate.d))
      parameterBox := by
    apply Real.contDiffOn_arcosh.comp (s := parameterBox)
      (f := fun q : ℝ × ℝ => (Rate.c - q.1) / Rate.d) (by fun_prop)
    exact fun _ hq => heavy_gap hq.1
  simp_rw [Rate.p, Rate.φ_eq]
  exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.sub ha))

private theorem parameters_smooth : ContDiffOn ℝ 1 parameters parameterBox := by
  have hx (q : ℝ × ℝ) (hq : q ∈ parameterBox) : 0 < q.1 := by
    linarith [hq.1.1]
  have hs : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => √q.1) parameterBox :=
    (show ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.1) parameterBox by fun_prop).sqrt
      (fun q hq => (hx q hq).ne')
  have hr : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => ratio q.1) parameterBox := by
    unfold ratio
    refine (hs.sub contDiffOn_const).div (hs.add contDiffOn_const) ?_
    intro q _
    change √q.1 + 2 ≠ 0
    positivity
  have hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => √(4 + (q.1 - 4) * q.2)) parameterBox := by
    refine (show ContDiffOn ℝ 1 (fun q : ℝ × ℝ => 4 + (q.1 - 4) * q.2) parameterBox
      by fun_prop).sqrt ?_
    intro q hq
    exact (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 4)
      (mul_nonneg (sub_nonneg.mpr hq.1.1) hq.2.1)).ne'
  have hb : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => 2 + √q.1) parameterBox :=
    contDiffOn_const.add hs
  have hc : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => 2 + √(4 + (q.1 - 4) * q.2)) parameterBox :=
    contDiffOn_const.add hu
  have hd : ContDiffOn ℝ 1 boxOffset parameterBox := by
    unfold boxOffset
    refine contDiffOn_const.mul ((hc.log ?_).sub (hb.log ?_))
    · intro q _
      change 2 + √(4 + (q.1 - 4) * q.2) ≠ 0
      positivity
    · intro q _
      change 2 + √q.1 ≠ 0
      positivity
  have hpow : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (4 : ℝ) ^ (Rate.p q.1)) parameterBox :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => (4 : ℝ)) parameterBox
      from contDiffOn_const).rpow power_smooth (fun _ _ => by norm_num)
  have ha := (hb.div hs (fun q hq => (sqrt_pos.mpr (hx q hq)).ne')).div_const (2 * π)
  have ho : ContDiffOn ℝ 1 boxOuter parameterBox :=
    (ha.mul hpow).mul (power_smooth.mul hd).exp
  exact (power_smooth.prodMk hr).prodMk (ho.prodMk hd)

/-- A simultaneous sup-metric estimate controls the sum of both real variations. -/
private theorem pair_variation {a b c d K D : ℝ} (h : dist (a, b) (c, d) ≤ K * D) :
    |a - c| + |b - d| ≤ 2 * K * D := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
  rw [mul_assoc, two_mul]
  exact add_le_add h.1 h.2

private theorem parameter_dist (x x' : X) (z z' : Time) :
    dist (x.val, clip z) (x'.val, clip z') ≤ dist x x' + dist z z' := by
  have ht : dist (clip z) (clip z') ≤ dist z z' := by
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    exact clip_diff _ _
  rw [Prod.dist_eq]
  exact max_le (le_add_of_nonneg_right dist_nonneg)
    (ht.trans (le_add_of_nonneg_left dist_nonneg))

/-- One constant works for the full physical transfer band and every
nonnegative logarithmic energy. -/
theorem exists_parameterBound : ∃ A, ParameterBound A := by
  have hb : IsCompact parameterBox := isCompact_Icc.prod isCompact_Icc
  have hc : Convex ℝ parameterBox := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨K, hK⟩ := parameters_smooth.exists_lipschitzOnWith (by decide) hc hb
  obtain ⟨M, hM⟩ := hb.exists_bound_of_continuousOn parameters_smooth.continuousOn
  let A := 1 + |M| + 2 * (K : ℝ)
  have hk : 0 ≤ (K : ℝ) := K.property
  have hA₁ : 1 ≤ A := by unfold A; linarith [abs_nonneg M]
  have hAM : M ≤ A := by unfold A; linarith [le_abs_self M]
  have hAK : 2 * (K : ℝ) ≤ A := by unfold A; linarith [abs_nonneg M]
  have hmem (x : X) (z : ℝ) : (x.val, clip z) ∈ parameterBox :=
    ⟨x.property, clip_mem z⟩
  have hsize (x : X) (z : Time) : |outer x z| ≤ A ∧ |offset x z| ≤ A := by
    have h := (hM _ (hmem x z)).trans hAM
    simp only [parameters, Prod.norm_mk, Real.norm_eq_abs, max_le_iff] at h
    exact h.2
  have hpair {u v : ℝ × ℝ} (hu : u ∈ parameterBox) (hv : v ∈ parameterBox) :
      dist (parameters u).1 (parameters v).1 ≤ (K : ℝ) * dist u v ∧
      dist (parameters u).2 (parameters v).2 ≤ (K : ℝ) * dist u v := by
    have h := hK.dist_le_mul _ hu _ hv
    rwa [Prod.dist_eq, max_le_iff] at h
  refine ⟨A, hA₁, ?_, ?_, fun x z => (hsize x z).1, fun x z => (hsize x z).2, ?_⟩
  · intro x
    obtain ⟨h₁, h₂⟩ := parameter_power x
    exact ⟨by linarith, by linarith⟩
  · intro x x'
    have he : dist (x.val, clip 0) (x'.val, clip 0) = dist x x' := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq]
    have h : dist (Rate.p x, ratio x) (Rate.p x', ratio x') ≤ (K : ℝ) * dist x x' := by
      have hh := (hpair (hmem x 0) (hmem x' 0)).1
      rw [he] at hh
      exact hh
    exact (pair_variation h).trans (mul_le_mul_of_nonneg_right hAK dist_nonneg)
  · intro x x' z z'
    have h : dist (outer x z, offset x z) (outer x' z', offset x' z') ≤
        (K : ℝ) * (dist x x' + dist z z') :=
      (hpair (hmem x z) (hmem x' z')).2.trans
        (mul_le_mul_of_nonneg_left (parameter_dist x x' z z') hk)
    exact (pair_variation h).trans
      (mul_le_mul_of_nonneg_right hAK (add_nonneg dist_nonneg dist_nonneg))

end Froissart.Kernel
