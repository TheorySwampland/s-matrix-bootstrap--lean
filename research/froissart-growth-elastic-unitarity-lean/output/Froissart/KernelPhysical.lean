module

public import Froissart.KernelCoordinate
public import Froissart.Projection
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The physical Mandelstam integral in two rapidity variables

The edge test is kept strict. On its complement the full density vanishes,
including at the Landau root itself. The product change of variables uses
one two-dimensional Jacobian, so neither an exchange of integrals nor any
measurability or integrability assumption on the input is needed.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter

namespace Froissart.Kernel

variable {x z u v : ℝ}

theorem transfer_strictMonoOn (hx : 4 < x) : StrictMonoOn (transfer x) (Ici 0) := by
  intro u hu v hv huv
  have h : cosh (delay x + u) < cosh (delay x + v) :=
    cosh_strictMonoOn (add_nonneg (delay_pos hx).le hu)
      (add_nonneg (delay_pos hx).le hv) (by linarith)
  unfold transfer
  exact mul_lt_mul_of_pos_left (by linarith) (half_pos (sub_pos.mpr hx))

theorem angle_transfer (hx : 4 < x) (u : ℝ) :
    angle x (transfer x u) = cosh (delay x + u) := by
  have ha := sub_pos.mpr hx
  unfold angle transfer
  field_simp
  <;> ring

theorem radial_transfer (hx : 4 < x) (hu : 0 ≤ u) :
    radial (angle x (transfer x u)) = sinh (delay x + u) := by
  rw [angle_transfer hx,radial,← sinh_sq,
    sqrt_sq (sinh_nonneg_iff.mpr (add_nonneg (delay_pos hx).le hu))]

theorem edge_transfer (hx : 4 < x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    edge x (transfer x u) (transfer x v) = transfer x (delay x + u + v) := by
  rw [edge,centre,width,radial_transfer hx hu,radial_transfer hx hv,
    angle_transfer hx u,angle_transfer hx v,transfer,
    show delay x + (delay x + u + v) = (delay x + u) + (delay x + v) by ring,
    cosh_add (delay x + u) (delay x + v)]
  ring

/-- Exact physical support on the entire quadrant, including the two axes. -/
theorem edge_lt_iff (hx : 4 < x) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    edge x (transfer x u) (transfer x v) < 4 * exp z ↔ 0 < remaining x z - u - v := by
  have h₀ : delay x + u + v ∈ Ici 0 := add_nonneg (add_nonneg (delay_pos hx).le hu) hv
  have h₁ : z + offset x z ∈ Ici 0 := offset_nonneg hx.le hz
  rw [edge_transfer hx hu hv,← transfer_offset hx hz,
    (transfer_strictMonoOn hx).lt_iff_lt h₀ h₁,remaining]
  constructor <;> intro h <;> linarith

theorem coord_transfer (hx : 4 < x) (hu : 0 ≤ u) :
    coord (ratio x) u = exp (-(delay x + u)) ^ 2 := by
  rw [coord,clip_eq hu,neg_add,exp_add,exp_neg_delay hx]

/- Separate the four exponential factors before taking square roots. -/

private theorem cosh_gap (r b : ℝ) :
    cosh r - cosh b = exp r / 2 * (1 - exp (b-r)) * (1 - exp (-b-r)) := by
  rw [cosh_eq,cosh_eq,
    show exp b = exp r * exp (b-r) by rw [← exp_add,show r+(b-r) = b by ring],
    show exp (-b) = exp r * exp (-b-r) by rw [← exp_add,show r+(-b-r) = -b by ring],
    show exp (-r) = exp r * exp (b-r) * exp (-b-r) by
      rw [← exp_add,← exp_add,show r+(b-r)+(-b-r) = -r by ring]]
  ring

private theorem sinh_scale (a : ℝ) :
    sinh a = exp a * (1 - exp (-a)^2) / 2 := by
  rw [sinh_eq,mul_sub,mul_one,show exp a * exp (-a)^2 = exp (-a) by
    rw [sq,← exp_add,← exp_add,show a+(-a + -a) = -a by ring]]

private theorem root_product (c a b d : ℝ) :
    (c * (cosh (a+b+d) - cosh (a+b))) * (c * (cosh (a+b+d) - cosh (a-b))) =
      (c/2 * exp (a+b+d))^2 * ((1 - exp (-d)) *
        denominator (exp (-a)^2,exp (-b)^2,exp (-d))) := by
  have h₁ : exp (-(a+b)-(a+b+d)) = exp (-a)^2 * exp (-b)^2 * exp (-d) := by
    simp only [sq,← exp_add]
    congr 1
    ring
  have h₂ : exp (a-b-(a+b+d)) = exp (-b)^2 * exp (-d) := by
    simp only [sq,← exp_add]
    congr 1
    ring
  have h₃ : exp (-(a-b)-(a+b+d)) = exp (-a)^2 * exp (-d) := by
    simp only [sq,← exp_add]
    congr 1
    ring
  rw [cosh_gap,cosh_gap,show a+b-(a+b+d) = -d by ring,h₁,h₂,h₃]
  simp only [denominator]
  ring

private theorem landau_scale (c a b d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    landauDensity (c * (cosh a * cosh b - 1)) (c * (sinh a * sinh b))
      (c * (cosh (a+b+d)-1)) =
    (c/2 * exp (a+b+d) *
      (√(1 - exp (-d)) * √(denominator (exp (-a)^2,exp (-b)^2,exp (-d)))))⁻¹ := by
  have h : 0 ≤ 1 - exp (-d) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))
  have hp : 0 < c/2 * exp (a+b+d) := by positivity
  rw [landauDensity,
    show c * (cosh (a+b+d)-1) - (c * (cosh a * cosh b - 1) + c * (sinh a * sinh b)) =
      c * (cosh (a+b+d) - cosh (a+b)) by rw [cosh_add a b]; ring,
    show c * (cosh (a+b+d)-1) - (c * (cosh a * cosh b - 1) - c * (sinh a * sinh b)) =
      c * (cosh (a+b+d) - cosh (a-b)) by rw [cosh_sub a b]; ring,
    root_product,sqrt_mul (sq_nonneg _),sqrt_sq hp.le,sqrt_mul h]

private theorem jac_scale (c a b d : ℝ) :
    c * sinh a * (c * sinh b) =
      (c/2 * exp (a+b+d)) * (c/2 * exp (-d) * ((1-exp (-a)^2)*(1-exp (-b)^2))) := by
  have h : exp a * exp b = exp (a+b+d) * exp (-d) := by
    rw [← exp_add,← exp_add,show a+b+d + -d = a+b by ring]
  rw [sinh_scale,sinh_scale]
  calc
    _ = c/2 * (c/2) * (exp a * exp b) * ((1-exp (-a)^2)*(1-exp (-b)^2)) := by ring
    _ = _ := by rw [h]; ring

/-- Cancellation on the physical component uses only the strictly positive
scale c e^(a+b+d)/2. The bounded-box estimate for the shape is unnecessary. -/
theorem rapidity_density (c a b d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    c * sinh a * (c * sinh b) *
      landauDensity (c * (cosh a * cosh b - 1)) (c * (sinh a * sinh b))
        (c * (cosh (a+b+d)-1)) =
      c/2 * (k d * regular (exp (-a)^2,exp (-b)^2,exp (-d))) := by
  have hp : 0 < c/2 * exp (a+b+d) := by positivity
  rw [jac_scale c a b d,landau_scale c a b d hc hd,mul_inv,mul_mul_mul_comm,
    mul_inv_cancel₀ hp.ne',one_mul]
  simp only [k,regular,div_eq_mul_inv,mul_inv]
  ring

/-- Physical kernel times the positive Jacobian. At the exact edge both
sides are zero. There is no upper cut on x or z. -/
theorem physical_density (hx : 4 < x) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    jac x u * jac x v * mandelstam x (transfer x u) (transfer x v) (4*exp z) =
      (x-4)/4 * (k (remaining x z-u-v) *
        shape (ratio x) u v (remaining x z-u-v)) := by
  have hs := edge_lt_iff hx hz hu hv
  by_cases hd : 0 < remaining x z-u-v
  · have ht : 4*exp z = (x-4)/2 *
        (cosh ((delay x+u) + (delay x+v) + (remaining x z-u-v)) - 1) := by
      rw [← transfer_offset hx hz,transfer,
        show delay x + (z + offset x z) =
          (delay x+u) + (delay x+v) + (remaining x z-u-v) by unfold remaining; ring]
    rw [mandelstam,if_pos (hs.mpr hd),ht,centre,width,
      radial_transfer hx hu,radial_transfer hx hv,angle_transfer hx u,angle_transfer hx v,
      shape,args,coord_transfer hx hu,coord_transfer hx hv,clip_eq hd.le,
      show (x-4)/4 = (x-4)/2/2 by ring]
    exact rapidity_density _ _ _ _ (half_pos (sub_pos.mpr hx)) hd
  rw [mandelstam,if_neg (mt hs.mp hd),k_zero (le_of_not_gt hd)]
  simp

/- The two positive rays parametrize the two entire spectral rays. -/

theorem transfer_image (hx : 4 < x) : transfer x '' Ioi 0 = Ioi 4 := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h := transfer_strictMonoOn hx (show (0:ℝ) ∈ Ici 0 from le_rfl)
      (show u ∈ Ici 0 from (mem_Ioi.mp hu).le) (mem_Ioi.mp hu)
    rw [transfer_zero hx] at h
    exact h
  intro ht
  have ht' : 4 < t := ht
  have ht₀ : 0 < t := by linarith
  have hz := log_pos ((one_lt_div (by norm_num : (0:ℝ) < 4)).mpr ht')
  have he : transfer x (log (t/4) + offset x (log (t/4))) = t := by
    rw [transfer_offset hx hz.le,exp_log (by positivity)]
    ring
  refine ⟨_,?_,he⟩
  rcases (offset_nonneg hx.le hz.le).eq_or_lt with h|h
  · rw [← h,transfer_zero hx] at he
    exact (ht'.ne he).elim
  exact h

theorem hasDerivAt_transfer (x u : ℝ) : HasDerivAt (transfer x) (jac x u) u := by
  have h : HasDerivAt (fun t : ℝ => cosh (delay x + t)) (sinh (delay x + u)) u := by
    simpa only [mul_one] using ((hasDerivAt_id' u).const_add (delay x)).cosh
  exact (h.sub_const 1).const_mul ((x-4)/2)

theorem jac_pos (hx : 4 < x) (hu : 0 ≤ u) : 0 < jac x u :=
  mul_pos (half_pos (sub_pos.mpr hx)) (sinh_pos_iff.mpr (add_pos_of_pos_of_nonneg (delay_pos hx) hu))

private theorem pair_image (hx : 4 < x) :
    Prod.map (transfer x) (transfer x) '' (Ioi 0 ×ˢ Ioi 0) = Ioi 4 ×ˢ Ioi 4 := by
  rw [prodMap_image_prod,transfer_image hx]

private theorem pair_inj (hx : 4 < x) :
    InjOn (Prod.map (transfer x) (transfer x)) (Ioi 0 ×ˢ Ioi 0) := by
  have h : InjOn (transfer x) (Ioi 0) :=
    (transfer_strictMonoOn hx).injOn.mono Ioi_subset_Ici_self
  exact h.prodMap h

private def pairJac (x : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (jac x p.1)).prodMap
    (ContinuousLinearMap.toSpanSingleton ℝ (jac x p.2))

private theorem pair_deriv (x : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (Prod.map (transfer x) (transfer x)) (pairJac x p) p :=
  (hasDerivAt_transfer x p.1).hasFDerivAt.prodMap p
    (hasDerivAt_transfer x p.2).hasFDerivAt

private theorem pair_abs_det (hx : 4 < x) {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    |(pairJac x p).det| = jac x p.1 * jac x p.2 := by
  have h : (pairJac x p).det = jac x p.1 * jac x p.2 := by
    rw [pairJac,ContinuousLinearMap.det,ContinuousLinearMap.coe_prodMap,LinearMap.det_prodMap]
    exact congrArg₂ (· * ·) (ContinuousLinearMap.det_toSpanSingleton (jac x p.1))
      (ContinuousLinearMap.det_toSpanSingleton (jac x p.2))
  rw [h,abs_of_pos (mul_pos (jac_pos hx (mem_Ioi.mp hp.1).le)
    (jac_pos hx (mem_Ioi.mp hp.2).le))]

/-- Product substitution with no use of iterated integrals. -/
theorem transfer_integral (hx : 4 < x) (f : ℝ × ℝ → ℝ) :
    (∫ p, f p ∂spectrum.prod spectrum) =
      ∫ p : ℝ × ℝ, jac x p.1 * jac x p.2 * f (transfer x p.1,transfer x p.2)
        ∂ray.prod ray := by
  unfold spectrum ray
  rw [Measure.prod_restrict,Measure.prod_restrict,← pair_image hx,
    integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (measurableSet_Ioi.prod measurableSet_Ioi)
      (fun p _ => (pair_deriv x p).hasFDerivWithinAt) (pair_inj hx) f]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp => ?_
  simpa only [smul_eq_mul,Prod.map_apply'] using
    congrArg (· * f (transfer x p.1,transfer x p.2)) (pair_abs_det hx hp)

theorem transfer_integrable_iff (hx : 4 < x) (f : ℝ × ℝ → ℝ) :
    Integrable f (spectrum.prod spectrum) ↔
      Integrable (fun p : ℝ × ℝ =>
        jac x p.1 * jac x p.2 * f (transfer x p.1,transfer x p.2)) (ray.prod ray) := by
  unfold spectrum ray
  rw [Measure.prod_restrict,Measure.prod_restrict]
  change IntegrableOn f (Ioi 4 ×ˢ Ioi 4) ((volume : Measure ℝ).prod (volume : Measure ℝ)) ↔
    IntegrableOn (fun p : ℝ × ℝ =>
      jac x p.1 * jac x p.2 * f (transfer x p.1,transfer x p.2)) (Ioi 0 ×ˢ Ioi 0)
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
  rw [← pair_image hx,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (measurableSet_Ioi.prod measurableSet_Ioi)
      (fun p _ => (pair_deriv x p).hasFDerivWithinAt) (pair_inj hx) f]
  refine integrableOn_congr_fun (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioi)
  simpa only [smul_eq_mul,Prod.map_apply'] using
    congrArg (· * f (transfer x p.1,transfer x p.2)) (pair_abs_det hx hp)

private theorem physical_ae (hx : 4 < x) (hz : 0 ≤ z) (a : ℝ × ℝ → ℝ) :
    (fun p : ℝ × ℝ => jac x p.1 * jac x p.2 *
      (mandelstam x (transfer x p.1) (transfer x p.2) (4*exp z) *
        a (transfer x p.1,transfer x p.2))) =ᵐ[ray.prod ray]
    (fun p => (x-4)/4 * (k (remaining x z-p.1-p.2) *
      shape (ratio x) p.1 p.2 (remaining x z-p.1-p.2) *
      a (transfer x p.1,transfer x p.2))) := by
  filter_upwards [ray_pair] with p hp
  simpa only [mul_assoc] using congrArg (· * a (transfer x p.1,transfer x p.2))
    (physical_density hx hz hp.1.le hp.2.le)

/-- The integrability of the original two-variable density can be checked
after substitution, independently of the value of its signed integral. -/
theorem physical_integrable_iff (hx : 4 < x) (hz : 0 ≤ z) (a : ℝ × ℝ → ℝ) :
    Integrable (fun p : ℝ × ℝ => mandelstam x p.1 p.2 (4*exp z) * a p)
        (spectrum.prod spectrum) ↔
      Integrable (fun p : ℝ × ℝ => k (remaining x z-p.1-p.2) *
          shape (ratio x) p.1 p.2 (remaining x z-p.1-p.2) *
          a (transfer x p.1,transfer x p.2)) (ray.prod ray) := by
  rw [transfer_integrable_iff hx,integrable_congr (physical_ae hx hz a)]
  have h : 0 < (x-4)/4 := div_pos (sub_pos.mpr hx) (by norm_num)
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr h.ne') _

theorem projection_scale (hx : 4 < x) :
    projectionFactor x * ((x-4)/4) = √((x-4)/x) / (2*π) := by
  have ha := sub_pos.mpr hx
  have hp : 0 < x := by linarith
  have hx' := sqrt_pos.mpr hp
  have ha' := sqrt_pos.mpr ha
  rw [projectionFactor,sqrt_mul hp.le,sqrt_div ha.le]
  field_simp
  <;> nlinarith [sq_sqrt ha.le]

/-- Exact physical two-rapidity formula for every signed input, with the
normalization of the partial-wave projection. -/
theorem physical (hx : 4 < x) (hz : 0 ≤ z) (a : ℝ × ℝ → ℝ) :
    projectionFactor x * integratePair x a (4*exp z) =
      √((x-4)/x) / (2*π) *
        ∫ p : ℝ × ℝ, k (remaining x z-p.1-p.2) *
          shape (ratio x) p.1 p.2 (remaining x z-p.1-p.2) *
          a (transfer x p.1,transfer x p.2) ∂ray.prod ray := by
  rw [integratePair,transfer_integral hx,integral_congr_ae (physical_ae hx hz a),
    integral_const_mul,← mul_assoc,projection_scale hx]

end Froissart.Kernel
