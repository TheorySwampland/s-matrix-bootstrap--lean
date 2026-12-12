module

public import Froissart.SeedSectorLevy
public import Froissart.SeedLogAngularRoot
public import Froissart.SeedOptical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual primitive on the physical angular segment

The primitive is the same entire divided difference used in the analytic
seed. Its value at the forward angle is verified independently using the
zero-transfer formula, including the factor of two in the derivative.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Real

namespace Froissart.SeedSector

open SeedSheet SeedTrajectory

variable {q r u X : ℝ} {x : ℝ → ℝ} {ν : Measure ℝ}

/-- q = (s - 4)/2 and u is the cosine of the scattering angle. -/
def physicalTransfer (q u : ℝ) : ℝ := -q * (1 - u)

def damping (q u : ℝ) : ℝ := (2 * √19 / (√19 + √(19 + q - q * u))) ^ 16

def parameters (q : ℝ) (x : ℝ → ℝ) (u : ℝ) : Triple :=
  (S false (physicalTransfer q u), (physicalTransfer q u : ℂ), H (x u))

def sample (q : ℝ) (x : ℝ → ℝ) (u r : ℝ) : ℂ :=
  (damping q u : ℂ) * integrand (parameters q x u) r

def averaged (ν : Measure ℝ) (q : ℝ) (x : ℝ → ℝ) (u : ℝ) : ℂ :=
  (damping q u : ℂ) * SeedTrajectory.integral ν (parameters q x u)

theorem physical_nonpos (hq : 0 ≤ q) (hu : u ≤ 1) : physicalTransfer q u ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sub_nonneg.mpr hu)

theorem point_sq (hq : 0 ≤ q) (hu : u ≤ 1) :
    point (√(q / 2)) u ^ 2 = (physicalTransfer q u : ℂ) := by
  have he : SeedLevy.frequency (√(q / 2)) u ^ 2 = q * (1 - u) := by
    rw [SeedLevy.frequency, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hu) (by norm_num))]
    ring
  rw [point, SeedLevy.iw, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, he, physicalTransfer]
  push_cast
  ring

theorem exp_H (y : ℝ) :
    Complex.exp (H y / 2) = (Real.exp ((8 + y) / 2) : ℂ) * (-Complex.I) := by
  rw [H_eq]
  exact SeedForward.exp_phase (8 + y)

private theorem eval_eq {t w : ℂ} (hw : w ^ 2 = t) (hw' : w.re < a) (y r : ℝ) :
    SeedEllipse.plain.eval (H y) (param false t w r) =
      -(H y / 2) * (Complex.exp (H y / 2) * bump (r * g) base y (SeedLevy.W a w)) := by
  change -(H y / 2) * Complex.exp ((1 + param false t w r) * (H y / 2)) = _
  refine congrArg (fun c : ℂ => -(H y / 2) * c) ?_
  rw [param, value_eq_sqrt false hw hw', bump, SeedLevy.W, ← Complex.exp_add, Complex.ofReal_mul]
  apply congrArg Complex.exp
  ring

theorem primitive_ordinary {t w : ℂ} (hw : w ^ 2 = t) (hr : w.re = 0) (hn : w ≠ 0)
    (y r : ℝ) :
    primitive (S false t) t (H y) r =
      Complex.I * quotient (r * g) base y (SeedLevy.W a w) (SeedLevy.W a (-w)) w := by
  have hp : w.re < a := by rw [hr]; exact a_pos
  have hm : (-w).re < a := by rw [Complex.neg_re, hr, neg_zero]; exact a_pos
  rw [primitive_eq false (H y) r hw hn, eval_eq hw hp, eval_eq ((neg_sq w).trans hw) hm,
    exp_H, quotient]
  ring

theorem primitive_forward (y r : ℝ) :
    primitive (S false 0) 0 (H y) r = Complex.I * diagonal (r * g) y slope₀ := by
  rw [primitive_zero, exp_H, diagonal, slope₀, SeedTrajectory.deriv]
  push_cast
  ring

theorem sample_eq (hq : 0 < q) (x : ℝ → ℝ) (r : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    sample q x u r =
      Complex.I * ((damping q u : ℂ) * direct (mode (√(q / 2))) (r * g) base x u) := by
  change (damping q u : ℂ) *
    primitive (S false (physicalTransfer q u)) (physicalTransfer q u) (H (x u)) r = _
  rcases hu.2.eq_or_lt with he | he
  · subst u
    rw [show physicalTransfer q 1 = 0 by simp [physicalTransfer], Complex.ofReal_zero,
      primitive_forward, direct_diagonal _ _ _ (mode_diagonal _)]
    ring
  · have hk : 0 < √(q / 2) := by positivity
    have hp : (point (√(q / 2)) u).re = 0 := by simp [point, SeedLevy.iw]
    have hn : point (√(q / 2)) u ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (SeedLevy.frequency_pos hk he).ne')
    rw [primitive_ordinary (point_sq hq.le hu.2) hp hn,
      direct_quotient _ _ _ (mode_quotient hk he)]
    ring

theorem Absorptive.congr {C : ℝ} {F G : ℝ → ℂ} (h : Absorptive C F)
    (he : EqOn F G (Icc (-1 : ℝ) 1)) : Absorptive C G :=
  ⟨h.imag.congr fun _ hu => by dsimp only; rw [he hu],
   h.plus.congr fun _ hu => by dsimp only; rw [he hu],
   h.minus.congr fun _ hu => by dsimp only; rw [he hu]⟩

theorem sample_absorptive (hq : 0 < q) (hx : Rate.PosLimit X x) (hr : r ∈ Icc (1 : ℝ) 2) :
    ∃ C : ℝ, Absorptive C (fun u => sample q x u r) := by
  obtain ⟨Y,hY⟩ := SeedLog.beta_posLimit hq.le 8
  have hb : Rate.PosLimit Y (damping q) := hY
  exact ⟨_, ((mode_data (√(q / 2))).absorptive (small_parameter hr) hx hb).congr
    fun _ hu => (sample_eq hq x r hu).symm⟩

theorem averaged_eq (ν : Measure ℝ) (q : ℝ) (x : ℝ → ℝ) (u : ℝ) :
    averaged ν q x u = ∫ r, sample q x u r ∂ν := by
  rw [averaged, SeedTrajectory.integral, ← integral_const_mul]; rfl

theorem averaged_piece (ν : Measure ℝ) (hq : 0 ≤ q) (x : ℝ → ℝ) (hu : u ≤ 1) :
    averaged ν q x u = SeedOptical.piece ν false (physicalTransfer q u) (H (x u)) := by
  have ht := (physical_nonpos hq hu).trans (by norm_num : (0 : ℝ) ≤ 19)
  rw [SeedOptical.piece_eq, SeedOptical.beta_real false ht, averaged, parameters,
    damping, Complex.ofReal_pow, show 19 - physicalTransfer q u = 19 + q - q * u by
      unfold physicalTransfer; ring]; rfl

theorem damping_continuous (q : ℝ) : Continuous (damping q) := by
  unfold damping
  fun_prop (disch := intro u; positivity)

theorem parameters_regular (q : ℝ) (x : ℝ → ℝ) (u : ℝ) :
    parameters q x u ∈ regular := regular_mk _ _ _

theorem parameters_continuous (hq : 0 ≤ q) (hx : ContinuousOn x (Icc (-1 : ℝ) 1)) :
    ContinuousOn (parameters q x) (Icc (-1 : ℝ) 1) := by
  have ht : Continuous (fun u => (physicalTransfer q u : ℂ)) := by unfold physicalTransfer; fun_prop
  have hs : ContinuousOn (S false) {z : ℂ | z.re < 19} :=
    fun _ hz => (S_diff (.inl hz)).continuousAt.continuousWithinAt
  have hl : ContinuousOn (fun u => H (x u)) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.add (Complex.continuous_ofReal.comp_continuousOn hx)
  refine (hs.comp ht.continuousOn ?_).prodMk (ht.continuousOn.prodMk hl)
  intro u hu
  change (physicalTransfer q u : ℂ).re < 19
  rw [Complex.ofReal_re]
  exact (physical_nonpos hq hu.2).trans_lt (by norm_num)

theorem sample_continuous (hq : 0 ≤ q) (hx : ContinuousOn x (Icc (-1 : ℝ) 1)) :
    ContinuousOn (Function.uncurry (sample q x)) (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) := by
  have h₁ : ContinuousOn (fun p : ℝ × ℝ => (parameters q x p.1, p.2))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) := by
    refine ContinuousOn.prodMk ?_ continuousOn_snd
    exact (parameters_continuous hq hx).comp continuousOn_fst (fun _ hp => hp.1)
  have h₂ := SeedTrajectory.joint_continuous.comp h₁
    (fun p _ => ⟨parameters_regular q x p.1, mem_univ _⟩)
  exact ((Complex.continuous_ofReal.comp (damping_continuous q)).comp continuous_fst).continuousOn.mul h₂

theorem averaged_continuous [IsFiniteMeasure ν] (hν : Supported ν) (hq : 0 ≤ q)
    (hx : ContinuousOn x (Icc (-1 : ℝ) 1)) :
    ContinuousOn (averaged ν q x) (Icc (-1 : ℝ) 1) :=
  (Complex.continuous_ofReal.comp (damping_continuous q)).continuousOn.mul
    ((integral_diff hν).continuousOn.comp (parameters_continuous hq hx)
      (fun u _ => parameters_regular q x u))

end Froissart.SeedSector
