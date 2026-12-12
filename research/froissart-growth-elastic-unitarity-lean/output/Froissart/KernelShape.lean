module

public import Froissart.KernelBound
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control of the regular part of the normalized kernel

All three coordinates in the denominator stay in a compact box. The
deficit enters the box with a clipped exponential, so the same estimates
hold on both sides of the moving edge. The singular factor automatically
turns off the unphysical half.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Froissart.Kernel

def clip (d : ℝ) := exp (-max 0 d)

theorem clip_mem (d : ℝ) : clip d ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩

theorem clip_eq {d : ℝ} (hd : 0 ≤ d) : clip d = exp (-d) := by
  rw [clip,max_eq_right hd]

theorem clip_diff (d e : ℝ) : |clip d - clip e| ≤ |d-e| := by
  have aux (a b : ℝ) (h : 0 ≤ a) (hab : a ≤ b) :
      |exp (-a) - exp (-b)| ≤ |a-b| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    have hb := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
    rw [← exp_add,show -a+(a-b) = -b by ring] at hb
    nlinarith [mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr h))
      (sub_nonneg.mpr hab)]
  have h : |max 0 d - max 0 e| ≤ |d-e| := by
    simpa using abs_max_sub_max_le_max (0:ℝ) d 0 e
  refine le_trans ?_ h
  unfold clip
  rcases le_total (max 0 d) (max 0 e) with h|h
  · exact aux _ _ (le_max_left _ _) h
  rw [abs_sub_comm,abs_sub_comm (max _ _)]
  exact aux _ _ (le_max_left _ _) h

def box := (Icc (0:ℝ) (1/4)) ×ˢ Icc (0:ℝ) (1/4) ×ˢ Icc (0:ℝ) 1

def denominator (p : ℝ × ℝ × ℝ) :=
  (1-p.1*p.2.1*p.2.2)*(1-p.1*p.2.2)*(1-p.2.1*p.2.2)

def regular (p : ℝ × ℝ × ℝ) := (1-p.1)*(1-p.2.1) / √(denominator p)

theorem denominator_pos {p : ℝ × ℝ × ℝ} (h : p ∈ box) : 0 < denominator p := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,hz,hz'⟩ := h
  have hab := mul_le_of_le_one_right ha (show p.2.1 ≤ 1 by linarith)
  have ha₁ := mul_le_of_le_one_right ha hz'
  have hb₁ := mul_le_of_le_one_right hb hz'
  have h₁ := mul_le_of_le_one_right (mul_nonneg ha hb) hz'
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem regular_smooth : ContDiffOn ℝ 1 regular box := by
  unfold regular
  refine ContDiffOn.div (by fun_prop) ((show ContDiffOn ℝ 1 denominator box by
    unfold denominator; fun_prop).sqrt (fun _ h => (denominator_pos h).ne')) ?_
  exact fun _ h => (sqrt_pos.mpr (denominator_pos h)).ne'

def coord (q u : ℝ) := (q * clip u)^2

def args (q u v d : ℝ) := (coord q u,coord q v,clip d)

def shape (q u v d : ℝ) := regular (args q u v d)

variable {q q' : ℝ}

theorem coord_mem (hq : q ∈ Icc (0:ℝ) (1/2)) (u : ℝ) :
    coord q u ∈ Icc (0:ℝ) (1/4) := by
  have ht := clip_mem u
  refine ⟨sq_nonneg _,?_⟩
  exact (pow_le_pow_left₀ (mul_nonneg hq.1 ht.1)
    ((mul_le_of_le_one_right hq.1 ht.2).trans hq.2) 2).trans_eq (by norm_num)

theorem coord_diff (hq : q ∈ Icc (0:ℝ) (1/2)) (hq' : q' ∈ Icc (0:ℝ) (1/2)) (u : ℝ) :
    |coord q u - coord q' u| ≤ |q-q'| := by
  have ht := clip_mem u
  have h₀ := mul_nonneg hq.1 ht.1
  have h₁ := mul_nonneg hq'.1 ht.1
  have hl := (mul_le_of_le_one_right hq.1 ht.2).trans hq.2
  have hm := (mul_le_of_le_one_right hq'.1 ht.2).trans hq'.2
  rw [coord,coord,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg h₀ h₁),
    ← sub_mul,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) ht.1) (by linarith)).trans
    (mul_le_of_le_one_right (abs_nonneg _) ht.2)

theorem args_mem (hq : q ∈ Icc (0:ℝ) (1/2)) (u v d : ℝ) : args q u v d ∈ box :=
  ⟨coord_mem hq _,coord_mem hq _,clip_mem _⟩

theorem args_diff (hq : q ∈ Icc (0:ℝ) (1/2)) (hq' : q' ∈ Icc (0:ℝ) (1/2)) (u v d e : ℝ) :
    dist (args q u v d) (args q' u v e) ≤ |q-q'| + |d-e| := by
  simp only [args,Prod.dist_eq,Real.dist_eq]
  exact max_le ((coord_diff hq hq' u).trans (le_add_of_nonneg_right (abs_nonneg _)))
    (max_le ((coord_diff hq hq' v).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((clip_diff d e).trans (le_add_of_nonneg_left (abs_nonneg _))))

structure ShapeBound (C : ℝ) : Prop where
  pos : 0 < C
  size : ∀ q ∈ Icc (0:ℝ) (1/2), ∀ u v d, |shape q u v d| ≤ C
  diff : ∀ q ∈ Icc (0:ℝ) (1/2), ∀ q' ∈ Icc (0:ℝ) (1/2), ∀ u v d e,
    |shape q u v d - shape q' u v e| ≤ C * (|q-q'| + |d-e|)

theorem exists_shapeBound : ∃ C, ShapeBound C := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : Convex ℝ box := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨K,hK⟩ := regular_smooth.exists_lipschitzOnWith (by decide) hc hb
  obtain ⟨M,hM⟩ := hb.exists_bound_of_continuousOn regular_smooth.continuousOn
  refine ⟨1 + |M| + K,by positivity,?_,?_⟩
  · intro q hq u v d
    have h := hM _ (args_mem hq u v d)
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_abs_self _).trans (by linarith [show 0 ≤ (K:ℝ) from K.property]))
  · intro q hq q' hq' u v d e
    have h := hK.dist_le_mul _ (args_mem hq u v d) _ (args_mem hq' u v e)
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul (le_add_of_nonneg_left (by positivity))
      (args_diff hq hq' u v d e) dist_nonneg (by positivity))

end Froissart.Kernel
