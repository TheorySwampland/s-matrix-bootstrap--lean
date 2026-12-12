module

public import Froissart.KernelVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized rapidity integral on the positive quadrant

The input can depend on both rapidities. The bounds are uniform in the
output coordinate R, even as it crosses zero.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Set Filter

namespace Froissart.Kernel

abbrev Packet := ℝ × ℝ → ℝ

structure Bounded (f : Packet) (B : ℝ) : Prop where
  measurable : Measurable f
  nonneg : 0 ≤ B
  size : ∀ u v : ℝ, 0 < u → 0 < v → |f (u,v)| ≤ B

def integrand (p q R : ℝ) (f : Packet) (z : ℝ × ℝ) :=
  w z.1 * w z.2 * (f z * factor p q z.1 z.2 (R-z.1-z.2))

def fold (p q R : ℝ) (f : Packet) := ∫ z, integrand p q R f z ∂ray.prod ray

variable {C B D p p' q q' R R' : ℝ} {f g : Packet}

theorem Bounded.integrand_measurable (hf : Bounded f B) (p q R : ℝ) :
    Measurable (integrand p q R f) := by
  have hw := w_measurable
  have hk := k_measurable.comp (show Measurable (fun z : ℝ × ℝ => R-z.1-z.2) by fun_prop)
  have ha : Measurable (fun z : ℝ × ℝ => shape q z.1 z.2 (R-z.1-z.2)) := by
    unfold shape regular denominator args coord clip
    fun_prop
  have hd : Measurable (fun z : ℝ × ℝ => decay p (R-z.1-z.2)) :=
    (show Measurable (fun z : ℝ × ℝ => exp (-(p*(R-z.1-z.2)))) by fun_prop).mul hk
  exact ((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul
    (hf.measurable.mul (ha.mul hd))

theorem ShapeBound.single (hc : ShapeBound C) (hp : 1 ≤ p)
    (hq : q ∈ Icc (0:ℝ) (1/2)) (hf : Bounded f B) (R : ℝ) :
    Integrable (integrand p q R f) (ray.prod ray) ∧ cost R * |fold p q R f| ≤ 32*C*B := by
  have hi := bound (R := R) (k_measurable.const_mul (4*C*B)) (integrable_k.const_mul _)
    (fun t => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.pos.le) hf.nonneg) (k_nonneg t))
    (hf.integrand_measurable p q R).aestronglyMeasurable
  have haux (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      cost (R-u-v) * ‖integrand p q R f (u,v)‖ ≤ w u*w v*(4*C*B*k (R-u-v)) := by
    rw [integrand,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (w_nonneg _) (w_nonneg _)),
      mul_left_comm,abs_mul,mul_left_comm (cost _)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (w_nonneg _) (w_nonneg _))
    exact (mul_le_mul (hf.size u v hu hv) (hc.factor_norm hp hq u v (R-u-v))
      (mul_nonneg (cost_pos _).le (abs_nonneg _)) hf.nonneg).trans_eq (by ring)
  obtain ⟨h₁,h₂⟩ := hi haux
  rw [Real.norm_eq_abs,integral_const_mul,integral_k] at h₂
  exact ⟨h₁,h₂.trans_eq (by ring)⟩

theorem fold_zero (p q : ℝ) (hR : R ≤ 0) (f : Packet) : fold p q R f = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ray_pair] with z hz
  simp [integrand,factor,decay,k_zero (by linarith [hz.1,hz.2] : R-z.1-z.2 ≤ 0)]

theorem ShapeBound.diff_bound (hc : ShapeBound C)
    (hp : 1 ≤ p) (hp' : p' ∈ Icc (1:ℝ) 2)
    (hq : q ∈ Icc (0:ℝ) (1/2)) (hq' : q' ∈ Icc (0:ℝ) (1/2))
    (hr : R'-R ∈ Icc (0:ℝ) 1) (hf : Bounded f B) (hg : Bounded g B)
    (hD : 0 ≤ D) (hd : ∀ u v : ℝ, 0 < u → 0 < v → |g (u,v) - f (u,v)| ≤ D) :
    cost R * |fold p' q' R' g - fold p q R f| ≤
      216 * C * B * (|p'-p| + |q'-q| + √(R'-R)) + 32*C*D := by
  let h := R'-R
  let H := fun d => C * B * modulus p p' q q' h d + 4 * C * D * k d
  have hB := hf.nonneg
  have hC := hc.pos
  have hm : Measurable H :=
    ((modulus_measurable _ _ _ _ _).const_mul _).add (k_measurable.const_mul _)
  have hI := (modulus_integrable p p' q q' h).const_mul (C*B)
  have hJ := integrable_k.const_mul (4*C*D)
  have hi : Integrable H := hI.add hJ
  have hH (d : ℝ) : 0 ≤ H d := add_nonneg
    (mul_nonneg (by positivity) (modulus_nonneg hr.1 _ _ _ _ _))
    (mul_nonneg (by positivity) (k_nonneg _))
  have hj := (hc.single hp hq hf R).1
  have hk := (hc.single hp'.1 hq' hg R').1
  have hmF : AEStronglyMeasurable (fun z => integrand p' q' R' g z - integrand p q R f z)
      (ray.prod ray) := (hk.sub hj).aestronglyMeasurable
  unfold fold
  rw [← integral_sub hk hj,← Real.norm_eq_abs]
  refine (bound (R := R) hm hi hH hmF ?_).2.trans ?_
  swap
  · unfold H
    rw [integral_add hI hJ,integral_const_mul,integral_const_mul,integral_k]
    have hh := mul_le_mul_of_nonneg_left (modulus_bound hr p p' q q') (mul_nonneg hC.le hB)
    unfold h
    linarith only [hh]
  intro u v hu hv
  let d := R-u-v
  have h₁ := hc.factor_diff hp hp' hq hq' hr.1 u v d
  have h₂ := hc.factor_norm hp hq u v d
  have hg' := mul_le_mul (hg.size u v hu hv) h₁
    (mul_nonneg (cost_pos _).le (abs_nonneg _)) hB
  have hd' := mul_le_mul (hd u v hu hv) h₂
    (mul_nonneg (cost_pos _).le (abs_nonneg _)) hD
  change cost d * ‖w u*w v*(g (u,v) * factor p' q' u v (R'-u-v)) -
    w u*w v*(f (u,v)*factor p q u v d)‖ ≤ w u*w v*H d
  rw [show R'-u-v = d+(R'-R) by unfold d; ring,← mul_sub,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (mul_nonneg (w_nonneg _) (w_nonneg _)),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (w_nonneg _) (w_nonneg _))
  rw [show g (u,v) * factor p' q' u v (d+(R'-R)) - f (u,v)*factor p q u v d =
    g (u,v) * (factor p' q' u v (d+(R'-R)) - factor p q u v d) +
      (g (u,v)-f (u,v)) * factor p q u v d by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (cost_pos d).le).trans ?_
  rw [abs_mul,abs_mul]
  unfold H h
  linarith only [hg',hd']

end Froissart.Kernel
