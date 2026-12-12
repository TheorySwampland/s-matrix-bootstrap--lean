module

public import Froissart.SeedTrajectory
public import Froissart.SeedWindow
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The parameter integral in three complex variables

All dependence on the signed square roots enters through a single
coordinate with real part at least one. The integral is holomorphic on the
larger open set where that coordinate is nonzero.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedTrajectory

open SeedSheet SeedEntire MeasureTheory Metric Set Filter
open scoped Topology ComplexConjugate

abbrev Triple := ℂ × ℂ × ℂ

def regular : Set Triple := {p | p.1 ≠ 0}
def integrand (p : Triple) (r : ℝ) := primitive p.1 p.2.1 p.2.2 r
def integral (ν : Measure ℝ) (p : Triple) := ∫ r, integrand p r ∂ν

theorem regular_open : IsOpen regular := isOpen_ne_fun continuous_fst continuous_const

theorem regular_mk (b : Bool) (z H : ℂ) : (S b z,z,H) ∈ regular := S_ne b z

theorem integrand_diff (r : ℝ) :
    DifferentiableOn ℂ (fun p => integrand p r) regular := by
  intro p hp
  have hs : DifferentiableAt ℂ (fun x : Triple => x.1) p := differentiableAt_fst
  have hz : DifferentiableAt ℂ (fun x : Triple => x.2.1) p := by fun_prop
  have hh : DifferentiableAt ℂ (fun x : Triple => x.2.2) p := by fun_prop
  have hu := ((center_differentiableAt hs hz hp).sub_const (base:ℂ)).const_mul (g:ℂ)
  have hv := (slope_differentiableAt hs hz hp).const_mul (g:ℂ)
  have hw : DifferentiableAt ℂ (fun x : Triple => (r:ℂ)*x.2.2/2) p := by
    simp_rw [div_eq_mul_inv]
    exact (hh.const_mul (r:ℂ)).mul_const _
  have he : DifferentiableAt ℂ (fun x : Triple => x.2.2/2) p := by
    simp_rw [div_eq_mul_inv]
    exact hh.mul_const _
  have hd := expDiv_differentiableAt hu hv hw hz
  exact ((hh.neg.mul he.cexp).mul hd).differentiableWithinAt

theorem integrand_continuous (p : Triple) : Continuous (integrand p) := by
  have hc := sinhcRoot_differentiable.continuous
  unfold integrand primitive expDiv
  fun_prop

theorem joint_continuous :
    ContinuousOn (fun q : Triple × ℝ => integrand q.1 q.2)
      (regular ×ˢ (univ : Set ℝ)) := by
  have hc := sinhcRoot_differentiable.continuous
  have ht := coshRoot_differentiable.continuous
  intro q hq
  have hn : 2*q.1.1 ≠ 0 := mul_ne_zero two_ne_zero hq.1
  apply ContinuousAt.continuousWithinAt
  unfold integrand primitive expDiv U V SeedEntire.center SeedEntire.slope
  fun_prop (disch := first | exact hn | exact pow_ne_zero _ hn)

variable {ν : Measure ℝ}
def Supported (ν : Measure ℝ) : Prop := ∀ᵐ r ∂ν, r ∈ Icc (1:ℝ) 2

theorem integrable [IsFiniteMeasure ν] (hs : Supported ν) (p : Triple) :
    Integrable (integrand p) ν := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (integrand_continuous p).continuousOn
  exact (integrable_const M).mono' (integrand_continuous p).aestronglyMeasurable
    (hs.mono (fun _ h => hM _ h))

theorem integral_diff [IsFiniteMeasure ν] (hs : Supported ν) :
    DifferentiableOn ℂ (integral ν) regular := by
  refine Complex.differentiableOn_integral_of_locally_dominated (μ := ν)
    (Φ := integrand) regular_open (fun p _ => (integrand_continuous p).aestronglyMeasurable)
    (ae_of_all _ integrand_diff) ?_
  intro p hp
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp (regular_open.mem_nhds hp)
  have hc := (isCompact_closedBall p r).prod (isCompact_Icc (a := (1:ℝ)) (b := 2))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (joint_continuous.mono (Set.prod_mono he (subset_univ _)))
  refine ⟨closedBall p r,closedBall_mem_nhds p hr,fun _ => C,integrable_const _,?_⟩
  exact hs.mono fun a ha y hy => hC (y,a) ⟨hy,ha⟩

theorem integral_reflect (ν : Measure ℝ) (s z H : ℂ) :
    integral ν (star s,star z,star H) = star (integral ν (s,z,H)) := by
  change _ = conj (∫ r, primitive s z H r ∂ν)
  rw [← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun r => primitive_star s z H r)

theorem integral_zero (ν : Measure ℝ) (b : Bool) (H : ℂ) :
    integral ν (S b 0,0,H) =
      -((deriv:ℂ) * ((∫ r, r ∂ν : ℝ):ℂ)) * Complex.exp (H/2) * H^2 := by
  unfold integral integrand
  simp only [primitive_zero, integral_mul_const,integral_neg,integral_const_mul]
  rw [integral_complex_ofReal (f := fun r : ℝ => r)]

theorem integral_norm [IsProbabilityMeasure ν] (hs : Supported ν) (b : Bool) (z H : ℂ) :
    ‖integral ν (S b z,z,H)‖ ≤ 2*g * ‖H‖^2 * Real.exp (H.re/2+2*g*‖H‖) := by
  have h : ∀ᵐ r ∂ν, ‖integrand (S b z,z,H) r‖ ≤
      2*g * ‖H‖^2 * Real.exp (H.re/2+2*g*‖H‖) :=
    hs.mono fun _ hr => primitive_norm b z H hr
  simpa only [integral,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const h

theorem integral_eq (ν : Measure ℝ) (b : Bool) (H : ℂ) {q z : ℂ} (hq : q^2 = z)
    (hne : q ≠ 0) : integral ν (S b z,z,H) =
      2 * SeedEllipse.averageSlope SeedEllipse.plain ν (param b z q) (param b z (-q)) H / q := by
  unfold SeedEllipse.averageSlope
  rw [← integral_const_mul,← integral_div]
  exact integral_congr_ae (ae_of_all _ fun r => primitive_eq b H r hq hne)

end Froissart.SeedTrajectory
