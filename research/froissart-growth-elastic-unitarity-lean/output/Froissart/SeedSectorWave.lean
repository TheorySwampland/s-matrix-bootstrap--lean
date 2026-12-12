module

public import Froissart.SeedSectorPrimitive
public import Froissart.RateFilter
public import Froissart.SeedEllipseCore
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer the sector to the same averaged direct waves

The parameter integral and angular projection are exchanged on a compact
product. Pairing both reflected transfers doubles the even projection.
The size bound on the imaginary part is a separate estimate.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedSector

/-- The scalar cone in each angular projection. -/
def WaveSector (z : ℂ) : Prop := 0 ≤ z.im ∧ |z.re| ≤ 100 * z.im

/-- The integral without the common speed/4 normalization. -/
def project (F : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ u in Ioc (-1 : ℝ) 1, F u * (legendre n u : ℂ)

variable {ν : Measure ℝ} {C q X s : ℝ} {z : ℂ} {x : ℝ → ℝ} {F : ℝ → ℂ}

theorem WaveSector.scale (h : WaveSector z) {a : ℝ} (ha : 0 ≤ a) :
    WaveSector ((a : ℂ) * z) := by
  simp only [WaveSector, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, abs_mul, abs_of_nonneg ha]
  exact ⟨mul_nonneg ha h.1, (mul_le_mul_of_nonneg_left h.2 ha).trans_eq (by ring)⟩

theorem WaveSector.integral {f : ℝ → ℂ} (hi : Integrable f ν)
    (hf : ∀ᵐ r ∂ν, WaveSector (f r)) : WaveSector (∫ r, f r ∂ν) := by
  have hr : Integrable (fun r => (f r).re) ν := hi.re
  have hm : Integrable (fun r => (f r).im) ν := hi.im
  have he : (∫ r, (f r).re ∂ν) = (∫ r, f r ∂ν).re := integral_re hi
  have he' : (∫ r, (f r).im ∂ν) = (∫ r, f r ∂ν).im := integral_im hi
  have hu := integral_mono_ae hr (hm.const_mul 100) (hf.mono fun _ h => (abs_le.mp h.2).2)
  have hl := integral_mono_ae (hm.const_mul (-100)) hr (hf.mono fun _ h =>
    by dsimp only; rw [neg_mul]; exact (abs_le.mp h.2).1)
  rw [integral_const_mul] at hu hl
  rw [WaveSector, ← he, ← he', abs_le]
  exact ⟨integral_nonneg_of_ae (hf.mono fun _ h => h.1), by rwa [neg_mul] at hl, hu⟩

theorem project_components (hF : ContinuousOn F (Icc (-1 : ℝ) 1)) (n : ℕ) :
    (project F n).re = 2 * Rate.pair (fun u => (F u).re) (legendre n) ∧
    (project F n).im = 2 * Rate.pair (fun u => (F u).im) (legendre n) := by
  let J := fun u => F u * (legendre n u : ℂ)
  have hc : ContinuousOn J (Icc (-1 : ℝ) 1) :=
    hF.mul (Complex.continuous_ofReal.comp (continuous_legendre n)).continuousOn
  have hi : IntegrableOn J (Ioc (-1 : ℝ) 1) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hr : (∫ u in Ioc (-1 : ℝ) 1, (J u).re) = (project F n).re := integral_re hi
  have hm : (∫ u in Ioc (-1 : ℝ) 1, (J u).im) = (project F n).im := integral_im hi
  rw [← hr, ← hm]
  simp only [J, Rate.pair, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add, sub_zero]
  constructor <;> ring

theorem Absorptive.project_sector (h : Absorptive C F)
    (hc : ContinuousOn F (Icc (-1 : ℝ) 1)) (n : ℕ) : WaveSector (project F n) := by
  have hi : ContinuousOn (fun u => (F u).im) (Icc (-1 : ℝ) 1) :=
    Complex.continuous_im.comp_continuousOn hc
  have hr : ContinuousOn (fun u => (F u).re) (Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hc
  have ha : ContinuousOn (fun u => 100 * (F u).im) (Icc (-1 : ℝ) 1) := continuousOn_const.mul hi
  have hb : ContinuousOn (fun u => -1 * (F u).re) (Icc (-1 : ℝ) 1) := continuousOn_const.mul hr
  have hp := (continuous_legendre n).continuousOn (s := Icc (-1 : ℝ) 1)
  have h₀ := h.imag.projection_nonneg n
  have h₁ := h.plus.projection_nonneg n
  have h₂ : 0 ≤ Rate.pair (fun u => 100 * (F u).im + (-1) * (F u).re) (legendre n) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using h.minus.projection_nonneg n
  rw [Rate.pair_add ha hr hp, Rate.pair_smul] at h₁
  rw [Rate.pair_add ha hb hp,
    Rate.pair_smul, Rate.pair_smul] at h₂
  obtain ⟨he, he'⟩ := project_components hc n
  rw [WaveSector, he, he', abs_le]
  exact ⟨mul_nonneg (by norm_num) h₀, by linarith only [h₁], by linarith only [h₂]⟩

theorem weighted_integrable [IsFiniteMeasure ν] (hν : SeedTrajectory.Supported ν)
    {G : ℝ → ℝ → ℂ} (hS : ContinuousOn (Function.uncurry G)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2)) (n : ℕ) :
    Integrable (Function.uncurry (fun u r => G u r * (legendre n u : ℂ)))
      ((volume.restrict (Ioc (-1 : ℝ) 1)).prod ν) := by
  let J (u r : ℝ) := G u r * (legendre n u : ℂ)
  have hJ : ContinuousOn (Function.uncurry J) (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) :=
    hS.mul ((Complex.continuous_ofReal.comp (continuous_legendre n)).comp continuous_fst).continuousOn
  have hs : ν.restrict (Icc (1 : ℝ) 2) = ν := Measure.restrict_eq_self_of_ae_mem hν
  have hj : IntegrableOn (Function.uncurry J) (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2)
      (volume.prod ν) := hJ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← hs, Measure.prod_restrict]
  exact hj.mono_set (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _))

theorem projected_integral [IsFiniteMeasure ν] (hν : SeedTrajectory.Supported ν)
    {G : ℝ → ℝ → ℂ} (hS : ContinuousOn (Function.uncurry G)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2)) (n : ℕ)
    (he : ∀ u, F u = ∫ r, G u r ∂ν)
    (hl : ∀ r ∈ Icc (1 : ℝ) 2, ∃ B : ℝ, Absorptive B (fun u => G u r)) :
    WaveSector (project F n) := by
  let J (u r : ℝ) := G u r * (legendre n u : ℂ)
  have hi := weighted_integrable hν hS n
  have hswap : project F n = ∫ r, project (fun u => G u r) n ∂ν := by
    refine Eq.trans ?_ (integral_integral_swap (f := J) hi)
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change F u * (legendre n u : ℂ) = ∫ r, G u r * (legendre n u : ℂ) ∂ν
    rw [he,integral_mul_const]
  rw [hswap]
  refine WaveSector.integral (f := fun r => project (fun u => G u r) n)
    hi.integral_prod_right (hν.mono ?_)
  intro r hr
  obtain ⟨_,h⟩ := hl r hr
  have ht : ContinuousOn (fun u : ℝ => (u,r)) (Icc (-1 : ℝ) 1) :=
    continuousOn_id.prodMk continuousOn_const
  have hs : ContinuousOn (fun u => G u r) (Icc (-1 : ℝ) 1) :=
    hS.comp ht (fun _ hu => ⟨hu,hr⟩)
  exact h.project_sector hs n

/-- The averaged sector uses Fubini on the same continuous integrand as
the amplitude. The PosLimit bounds need not be uniform in r. -/
theorem averaged_sector [IsFiniteMeasure ν] (hν : SeedTrajectory.Supported ν)
    (hq : 0 < q) (hx : Rate.PosLimit X x) (hc : ContinuousOn x (Icc (-1 : ℝ) 1)) (n : ℕ) :
    WaveSector (project (averaged ν q x) n) := by
  exact projected_integral (F := averaged ν q x) (G := sample q x) hν
    (sample_continuous hq.le hc) n (averaged_eq ν q x)
    (fun _ hr => sample_absorptive hq hx hr)

theorem project_symmetric (hF : ContinuousOn F (Icc (-1 : ℝ) 1)) {n : ℕ} (hn : Even n) :
    (∫ u in (-1 : ℝ)..1, (F u + F (-u)) * (legendre n u : ℂ)) = 2 * project F n := by
  have hF' : ContinuousOn (fun u => F (-u)) (Icc (-1 : ℝ) 1) :=
    hF.comp continuous_neg.continuousOn fun _ hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hp := (Complex.continuous_ofReal.comp (continuous_legendre n)).continuousOn
    (s := Icc (-1 : ℝ) 1)
  have h₁ : IntervalIntegrable (fun u => F u * (legendre n u : ℂ)) volume (-1) 1 :=
    (hF.mul hp).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable (fun u => F (-u) * (legendre n u : ℂ)) volume (-1) 1 :=
    (hF'.mul hp).intervalIntegrable_of_Icc (by norm_num)
  have href := intervalIntegral.integral_comp_neg (fun u => F u * (legendre n u : ℂ))
    (a := -1) (b := 1)
  simp only [legendre_neg, hn.neg_one_pow, one_mul, neg_neg] at href
  simp only [add_mul]
  rw [intervalIntegral.integral_add h₁ h₂, href, two_mul,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] <;> rfl

/-- The normalization is the one in SeedEllipse.wave. The only relation
to the chosen transfer function is equality on the closed physical interval. -/
theorem wave_sector [IsFiniteMeasure ν] (hν : SeedTrajectory.Supported ν) (hs : 4 < s)
    (hx : Rate.PosLimit X x) (hc : ContinuousOn x (Icc (-1 : ℝ) 1)) {d : ℂ → ℂ}
    (he : ∀ u ∈ Icc (-1 : ℝ) 1, d (transferOfCos s u) =
      averaged ν ((s - 4) / 2) x u + averaged ν ((s - 4) / 2) x (-u))
    {n : ℕ} (hn : Even n) :
    0 ≤ (SeedEllipse.wave d n s).im ∧
      |(SeedEllipse.wave d n s).re| ≤ 100 * (SeedEllipse.wave d n s).im := by
  let q := (s - 4) / 2
  have hq : 0 < q := by unfold q; linarith
  have hI : SeedEllipse.wave d n s = ((Real.sqrt ((s - 4) / s) / 4 : ℝ) : ℂ) *
      (2 * project (averaged ν q x) n) := by
    rw [SeedEllipse.wave, ← project_symmetric (averaged_continuous hν hq.le hc) hn]
    refine congrArg (fun y : ℂ => ((Real.sqrt ((s - 4) / s) / 4 : ℝ) : ℂ) * y) ?_
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    dsimp only
    rw [he u hu]
  have hA := (averaged_sector hν hq hx hc n).scale (by norm_num : (0 : ℝ) ≤ 2)
  rw [Complex.ofReal_ofNat] at hA
  rw [hI]
  exact hA.scale (by positivity)

end Froissart.SeedSector
