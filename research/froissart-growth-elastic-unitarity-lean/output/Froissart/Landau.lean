module

public import Froissart.Product
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The physical branch of the Mandelstam kernel

With `a = xy`, `d = √(x²−1)√(y²−1)`, the inverse square-root density starts
at `a + d`. The other interval on which its radicand is positive is excluded.
The substitutions below take place on open intervals, hence require no value
of the derivative of an inverse function at the branch point.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace Froissart

def landauDensity (a d z : ℝ) : ℝ := (√((z - (a + d)) * (z - (a - d))))⁻¹

theorem landauDensity_pos {a d z : ℝ} (hd : 0 < d) (hz : a + d < z) :
    0 < landauDensity a d z :=
  inv_pos.mpr (sqrt_pos.mpr (mul_pos (sub_pos.mpr hz) (sub_pos.mpr (by linarith))))

private theorem image_rapidity (a : ℝ) {d : ℝ} (hd : 0 < d) :
    (fun u => a + d * cosh u) '' Ioi 0 = Ioi (a + d) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hc : 1 < cosh u := by
      simpa using cosh_strictMonoOn (show (0:ℝ) ∈ Ici 0 from le_rfl)
        (show u ∈ Ici 0 from (mem_Ioi.mp hu).le) (mem_Ioi.mp hu)
    exact add_lt_add_right (lt_mul_of_one_lt_right hd hc) a
  · intro hz
    have h : 1 < (z - a) / d := (lt_div_iff₀ hd).mpr (by linarith [mem_Ioi.mp hz])
    refine ⟨arcosh ((z - a) / d), arcosh_pos h, ?_⟩
    change a + d * cosh (arcosh ((z - a) / d)) = z
    rw [cosh_arcosh h.le, mul_div_cancel₀ _ hd.ne', add_sub_cancel]

private theorem landau_jacobian (a : ℝ) {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    d * sinh u * landauDensity a d (a + d * cosh u) = 1 := by
  have hp := mul_pos hd (sinh_pos_iff.mpr hu)
  have he : (a + d * cosh u - (a + d)) * (a + d * cosh u - (a - d)) = (d * sinh u) ^ 2 := by
    linear_combination d^2 * cosh_sq_sub_sinh_sq u
  rw [landauDensity, he, Real.sqrt_sq hp.le, mul_inv_cancel₀ hp.ne']

/-- Change of variable valid for any real integrand, in Bochner's integral convention. -/
theorem landau_integral (a : ℝ) {d : ℝ} (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ z in Ioi (a + d), g z * landauDensity a d z) =
      ∫ u in Ioi 0, g (a + d * cosh u) := by
  let f := fun u => a + d * cosh u
  have hdv : ∀ u ∈ Ioi 0, HasDerivWithinAt f (d * sinh u) (Ioi 0) u :=
    fun u _ => (((hasDerivAt_cosh u).const_mul d).const_add a).hasDerivWithinAt
  have hm : MonotoneOn f (Ioi 0) := by
    intro u hu v hv huv
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (cosh_strictMonoOn.monotoneOn (mem_Ioi.mp hu).le (mem_Ioi.mp hv).le huv) hd.le) _
  rw [← image_rapidity a hd, integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hdv hm]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [smul_eq_mul, mul_left_comm, landau_jacobian a hd (mem_Ioi.mp hu), mul_one]

/-- The standard product formula on the unbounded component, with both endpoints explicit. -/
theorem qLeg_mul (n : ℕ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    qLeg n x * qLeg n y =
      ∫ z in Ioi (x*y + radial x * radial y),
        qLeg n z * landauDensity (x*y) (radial x * radial y) z := by
  rw [landau_integral _ (mul_pos (radial_pos hx) (radial_pos hy)), qLeg_mul_rapidity n hx hy]
  rfl

/-- The singularity at the upper root and the tail at infinity are integrable together. -/
theorem integrableOn_qLeg_landau (n : ℕ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    IntegrableOn (fun z => qLeg n z * landauDensity (x*y) (radial x * radial y) z)
      (Ioi (x*y + radial x * radial y)) := by
  apply Integrable.of_integral_ne_zero
  rw [← qLeg_mul n hx hy]
  exact (mul_pos (qLeg_pos n hx) (qLeg_pos n hy)).ne'

end Froissart
