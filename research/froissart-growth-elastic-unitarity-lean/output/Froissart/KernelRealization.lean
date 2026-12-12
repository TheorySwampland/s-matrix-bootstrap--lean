module

public import Froissart.KernelPhysical
public import Froissart.KernelLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The diagonal is exactly the physical double spectrum

The projection is evaluated at the same energy and with the same jump
as in the original wave. Absolute integrability is proved separately from
the change of variables.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set

namespace Froissart.Kernel

open Profile (X Time Input State)

def scale (x z : ℝ) := ((4:ℝ) ^ Rate.p x)^2 * exp (Rate.p x * remaining x z)

theorem phase_scale {x : ℝ} (hx : 4 < x) :
    √((x-4)/x) = (2+√x)/√x * exp (-(delay x/2)) := by
  have h₀ : 0 < x := by linarith
  have h₁ := sub_pos.mpr hx
  have he : exp (-(delay x/2))^2 = ratio x := by
    rw [sq,← exp_add,show -(delay x/2) + -(delay x/2) = -delay x by ring,exp_neg_delay hx]
  rw [sqrt_div h₁.le]
  have ht : √(x-4) = (2+√x) * exp (-(delay x/2)) := by
    have hp : 0 ≤ (2+√x) * exp (-(delay x/2)) := by positivity
    rw [← sqrt_sq hp,mul_pow,he,ratio_mul hx.le]
  rw [ht]
  ring

theorem weight_cost (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Profile.weight x (4*exp z) * cost z = (4:ℝ)^Rate.p x * exp (Rate.p x * z) := by
  rw [Profile.weight,cost,max_eq_right hz,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),
    log_exp,Real.mul_rpow (by norm_num) (exp_pos _).le,
    Real.rpow_def_of_pos (exp_pos _),log_exp,mul_comm z,inv_pow,mul_assoc,
    inv_mul_cancel₀ (by positivity),mul_one]

theorem coefficient {x z : ℝ} (hx : 4 < x) (hz : 0 ≤ z) :
    Profile.weight x (4*exp z) * (outer x z * (cost z * damp (Rate.p x) (delay x))) =
      √((x-4)/x)/(2*π)*scale x z := by
  have he : exp (Rate.p x*z) * exp (Rate.p x*offset x z) * damp (Rate.p x) (delay x) =
      exp (-(delay x/2)) * exp (Rate.p x * remaining x z) := by
    rw [damp,remaining,← exp_add,← exp_add,← exp_add]
    ring_nf
  rw [phase_scale hx,outer,scale]
  calc
    _ = ((2+√x)/√x/(2*π) * (4:ℝ)^Rate.p x) *
        (Profile.weight x (4*exp z) * cost z) *
        exp (Rate.p x * offset x z) * damp (Rate.p x) (delay x) := by ring
    _ = _ := by
      rw [weight_cost x hz]
      linear_combination ((2+√x)/√x/(2*π) * ((4:ℝ)^Rate.p x)^2) * he

variable {A C P : ℝ} {x : X} {z : Time}

theorem integral_density (F : Input) (hx : 4 < x.val) (z : Time) :
    (fun p : ℝ × ℝ => k (remaining x z-p.1-p.2) *
      shape (ratio x) p.1 p.2 (remaining x z-p.1-p.2) *
      phasePair (Profile.lift F x) (transfer x p.1,transfer x p.2)) =ᵐ[ray.prod ray]
    (fun p => scale x z * integrand (Rate.p x) (ratio x) (remaining x z) (packet F F x) p) := by
  filter_upwards [ray_pair] with p hp
  have h := packet_transfer F hx hp.1 hp.2
  change phasePair (Profile.lift F x) _ = _ at h
  have he : exp (Rate.p x * remaining x z) * exp (-(Rate.p x * (remaining x z-p.1-p.2))) =
      exp (Rate.p x * (p.1+p.2)) := by rw [← exp_add]; congr 1; ring
  rw [h,scale,integrand,factor,decay,← he]
  ring

theorem physical_integrable (F : Input) (hx : 4 < x.val) {y : ℝ} (hy : 4 ≤ y) :
    Integrable (fun p : ℝ × ℝ => mandelstam x p.1 p.2 y * phasePair (Profile.lift F x) p)
      (spectrum.prod spectrum) := by
  obtain ⟨_,_,_,h⟩ := estimate_exists
  let z := Profile.variableTime y
  have hey : 4 * exp z.val = y := Profile.energy_variableTime hy
  rw [← hey,physical_integrable_iff hx z.property,integrable_congr (integral_density F hx z)]
  exact (h.integrable F F x _).const_mul _

theorem weighted_response (F : Input) (hx : 4 < x.val) (z : Time) :
    Profile.weight x (Profile.energy z) * response F F x z =
      quadratic x (Profile.lift F x) (Profile.energy z) := by
  rw [response,ite_eq_left hx,Profile.energy,quadratic,physical hx z.property,
    integral_congr_ae (integral_density F hx z),integral_const_mul,
    ← mul_assoc,coefficient hx z.property]
  unfold fold
  ring

theorem Estimate.realizes (h : Estimate A C P) : Profile.Realizes h.operator where
  threshold F x hx z := response_four F F hx z
  physical F x hx y hy := by
    rw [Profile.density,Profile.ofTransfer_eq,h.operator_read]
    have hh := weighted_response F hx (Profile.variableTime y)
    rwa [Profile.energy_variableTime hy] at hh

/-- Existence of the bounded real bilinear map, with the actual physical
normalization (including the endpoint extension) built in. -/
theorem exists_realization : ∃ Q : Profile.Kernel, Profile.Realizes Q := by
  obtain ⟨_,_,_,h⟩ := estimate_exists
  exact ⟨h.operator,h.realizes⟩

/-- Every bounded realization has the same diagonal. Symmetry off the
diagonal is not needed in the fixed-point argument. -/
theorem diagonal_unique {Q Q' : Profile.Kernel} (h : Profile.Realizes Q)
    (h' : Profile.Realizes Q') (F : Input) : Q F F = Q' F F := by
  apply Profile.read_ext
  intro x z
  rcases x.property.1.eq_or_lt with hx|hx
  · rw [h.threshold F x hx.symm z,h'.threshold F x hx.symm z]
  have he := (h.physical F x hx _ (Profile.energy_ge z)).trans
    (h'.physical F x hx _ (Profile.energy_ge z)).symm
  rw [Profile.density,Profile.density,Profile.ofTransfer_eq,Profile.ofTransfer_eq,
    Profile.variableTime_energy] at he
  exact mul_left_cancel₀ (Profile.weight_pos _ (Profile.energy_ge z)).ne' he

end Froissart.Kernel
