module

public import Froissart.SeedWeight
public import Froissart.BackgroundWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The background transfer jump on the full half-strip

Use the reciprocal square root of transfer energy as a coordinate. Its
closed endpoint at infinite energy removes the growth of the argument of
the reflected square root. The other factors are bounded on compact sets.
-/

@[expose] public section

noncomputable section

open Real Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.SeedJump

open Profile (Input X Time read)
open Background

def Fits (f : X → Time → ℂ) := ∃ F : Input, ∀ x z, read F x z = f x z

variable {f g : X → Time → ℂ} {a b : ℝ}

theorem Fits.add (hf : Fits f) (hg : Fits g) : Fits (fun x z => f x z + g x z) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact ⟨F+G,fun x z => by dsimp only; rw [← hF,← hG]; rfl⟩

theorem Fits.mul (hf : Fits f) (hg : Fits g) : Fits (fun x z => f x z * g x z) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact ⟨F*G,fun x z => by dsimp only; rw [← hF,← hG]; rfl⟩

theorem Fits.congr (hf : Fits f) (he : ∀ x z, f x z = g x z) : Fits g := by
  obtain ⟨F,hF⟩ := hf
  exact ⟨F,fun x z => (hF x z).trans (he x z)⟩

/-- A joint local square-root modulus and a uniform bound imply membership. -/
theorem fits_of_half {M : ℝ} (hm : 0 ≤ M) (hf : ∀ x z, ‖f x z‖ ≤ M)
    (hv : ∀ x y z t, dist x y + dist z t ≤ 1 → dist (f x z) (f y t) ≤
      M * √(dist x y + dist z t)) : Fits f := by
  have h (x y : X) (z t : Time) : dist (f x z) (f y t) ≤
      2*M * (dist x y+dist z t)^(1/8:ℝ) := by
    let d := dist x y + dist z t
    have hd : 0 ≤ d := by unfold d; positivity
    rcases le_total d 1 with h|h
    · refine (hv x y z t h).trans (mul_le_mul (by linarith) ?_ (sqrt_nonneg _) (by positivity))
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_ge' hd h (by norm_num) (by norm_num)
    have hh := (dist_le_norm_add_norm (f x z) (f y t)).trans (add_le_add (hf _ _) (hf _ _))
    rw [← two_mul] at hh
    exact hh.trans (le_mul_of_one_le_right (by positivity) (one_le_rpow h (by norm_num)))
  have hb : Profile.Bounds Profile.eighth f (2*M) := by
    refine ⟨by positivity, fun x z => (hf x z).trans (by linarith),?_,?_⟩
    · intro x y z
      simpa only [dist_self,add_zero] using h x y z z
    intro x z t
    change _ ≤ _ * dist z t ^ (1/8:ℝ)
    simpa only [dist_self,zero_add] using h x x z t
  exact ⟨hb.pack,hb.unpack⟩

def box := (Icc (4:ℝ) (35/2)) ×ˢ Icc (0:ℝ) 1

def inv (z : Time) := exp (-(z.val/2))

def arg (x : X) (z : Time) : ℝ × ℝ := (x.val, inv z)

theorem inv_positive (z : Time) : 0 < inv z := exp_pos _

theorem arg_mem (x : X) (z : Time) : arg x z ∈ box :=
  ⟨x.property, (inv_positive z).le,exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg z.property (by norm_num : (0:ℝ) ≤ 2)))⟩

theorem arg_dist (x y : X) (z t : Time) : dist (arg x z) (arg y t) ≤ dist x y + dist z t := by
  rw [arg,arg,Prod.dist_eq]
  refine max_le (le_add_of_nonneg_right dist_nonneg) ?_
  refine le_trans ?_ (le_add_of_nonneg_left dist_nonneg)
  change dist (inv z) (inv t) ≤ dist z t
  rw [Subtype.dist_eq z,Real.dist_eq,Real.dist_eq,inv,inv,
    ← Kernel.clip_eq (div_nonneg z.property (by norm_num : (0:ℝ) ≤ 2)),← Kernel.clip_eq (div_nonneg t.property (by norm_num : (0:ℝ) ≤ 2))]
  refine (Kernel.clip_diff _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_self (abs_nonneg _) (by norm_num)

theorem compact_box : IsCompact box := isCompact_Icc.prod isCompact_Icc

theorem convex_box : Convex ℝ box := (convex_Icc _ _).prod (convex_Icc _ _)

theorem fits_smooth {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g box) :
    Fits (fun x z => (g (arg x z) : ℂ)) := by
  obtain ⟨K,hK⟩ := hg.exists_lipschitzOnWith (by decide) convex_box compact_box
  obtain ⟨M,hM⟩ := compact_box.exists_bound_of_continuousOn hg.continuousOn
  refine fits_of_half (M := |M|+K) (by positivity) ?_ ?_
  · intro x z
    rw [Complex.norm_real]
    exact (hM _ (arg_mem x z)).trans ((le_abs_self _).trans (le_add_of_nonneg_right K.property))
  intro x y z t h
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
  have ht := hK.dist_le_mul _ (arg_mem x z) _ (arg_mem y t)
  have hh : dist x y + dist z t ≤ √(dist x y + dist z t) :=
    le_sqrt_of_sq_le (by nlinarith [dist_nonneg (x := x) (y := y),dist_nonneg (x := z) (y := t)])
  exact ht.trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg _))
    ((arg_dist x y z t).trans hh) dist_nonneg (by positivity))

theorem sqrt_dist (a b : ℝ) : dist (√a) (√b) ≤ √(dist a b) := by
  apply le_sqrt_of_sq_le
  rw [Real.dist_eq,sq_abs,Real.dist_eq]
  have h : |√a ^ 2 - √b ^ 2| ≤ |a-b| := by
    rw [sq_sqrt',sq_sqrt']
    exact abs_max_sub_max_le_abs _ _ _
  rcases le_total (√a) (√b) with hh|hh
  · nlinarith [(neg_le_abs _).trans h, mul_le_mul_of_nonneg_left hh (sqrt_nonneg a)]
  · nlinarith [(le_abs_self _).trans h, mul_le_mul_of_nonneg_left hh (sqrt_nonneg b)]

theorem fits_sqrt {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g box) :
    Fits (fun x z => ((√(g (arg x z)) : ℝ) : ℂ)) := by
  obtain ⟨K,hK⟩ := hg.exists_lipschitzOnWith (by decide) convex_box compact_box
  obtain ⟨M,hM⟩ := compact_box.exists_bound_of_continuousOn hg.continuousOn.sqrt
  refine fits_of_half (M := |M|+√K) (by positivity) ?_ ?_
  · intro x z
    rw [Complex.norm_real]
    exact (hM _ (arg_mem x z)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (sqrt_nonneg _)))
  intro x y z t _
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
  have ht := hK.dist_le_mul _ (arg_mem x z) _ (arg_mem y t)
  refine (sqrt_dist _ _).trans ((sqrt_le_sqrt
    (ht.trans (mul_le_mul_of_nonneg_left (arg_dist x y z t) K.property))).trans ?_)
  refine (Real.sqrt_mul (show 0 ≤ (K:ℝ) by positivity) (dist x y + dist z t)).le.trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sqrt_nonneg _)

theorem chart_fits : Fits (fun x _ => chart 17 true x.val) := by
  refine fits_of_half (M := 1) zero_le_one ?_ ?_
  · intro x z
    rw [chart,norm_inv]
    exact inv_le_one_of_one_le₀ (denom_ge (by norm_num) _ _)
  intro x y z t _
  rw [one_mul]
  have h := chart_holder (by norm_num : (4:ℝ) ≤ 17)
    (b := true) (z := (x.val:ℂ)) (w := (y.val:ℂ)) (by simp [OnSide]) (by simp [OnSide])
  rw [← sqrt_eq_rpow,dist_eq_norm (x.val:ℂ),← Complex.ofReal_sub,Complex.norm_real,
    ← dist_eq_norm] at h
  exact h.trans (sqrt_le_sqrt (le_add_of_nonneg_right dist_nonneg))

def reflected (u : ℝ × ℝ) := u.2 / (u.2*√17 + √((13+u.1)*u.2^2+4))

theorem reflected_smooth : ContDiffOn ℝ 1 reflected box := by
  have hh (u : ℝ × ℝ) (hu : u ∈ box) : 0 < (13+u.1)*u.2^2 + 4 := by
    have hu' : 0 < 13+u.1 := by linarith [hu.1.1]
    positivity
  have hs := (show ContDiffOn ℝ 1 (fun u : ℝ × ℝ => (13+u.1)*u.2^2+4) box by
    fun_prop).sqrt (fun u hu => (hh u hu).ne')
  exact contDiffOn_snd.div ((contDiffOn_snd.mul contDiffOn_const).add hs)
    fun u hu => (add_pos_of_nonneg_of_pos (mul_nonneg hu.2.1 (sqrt_nonneg _))
      (sqrt_pos.mpr (hh _ hu))).ne'

theorem energy_inv (z : Time) : Profile.energy z * inv z ^ 2 = 4 := by
  rw [Profile.energy,inv,sq,← exp_add,mul_assoc,← exp_add]
  ring_nf
  simp

theorem reflected_eq (x : X) (z : Time) : reflected (arg x z) =
    realProfile 17 (4-x.val-Profile.energy z) := by
  have hu := inv_positive z
  have he : (13+x.val)*inv z^2+4 = inv z^2 * (17-(4-x.val-Profile.energy z)) := by
    linarith only [energy_inv z]
  change inv z / (inv z * √17 + √((13+x.val)*inv z^2+4)) = _
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hu.le,← mul_add,realProfile]
  rw [div_mul_eq_div_div,div_self hu.ne',one_div]

theorem velocity_fits :
    Fits (fun _ z => (↑(√(Profile.energy z - 17) / Profile.energy z) : ℂ)) := by
  have h₁ := fits_smooth (g := fun p => p.2 / 4) (by fun_prop)
  have h₂ := fits_sqrt (g := fun p => 4-17*p.2^2) (by fun_prop)
  apply (h₁.mul h₂).congr
  intro x z
  change (↑(inv z / 4) : ℂ) * (↑(√(4-17*inv z^2)) : ℂ) = _
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hu := inv_positive z
  have hy : 0 < Profile.energy z := by unfold Profile.energy; positivity
  have he : 4-17*inv z^2 = inv z^2 * (Profile.energy z - 17) := by
    linarith only [energy_inv z]
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hu.le,eq_div_iff hy.ne']
  calc
    _ = (Profile.energy z * inv z^2) / 4 * √(Profile.energy z-17) := by ring
    _ = _ := by rw [energy_inv]; ring

theorem decay_fits :
    Fits (fun _ z => ((↑(Profile.energy z ^ SeedWeight.budget) : ℂ))⁻¹) := by
  let c := (4:ℝ)^SeedWeight.budget
  let g (z : Time) := c⁻¹ * exp (-(SeedWeight.budget * z.val))
  have hc : 1 ≤ c := one_le_rpow (by norm_num) (by norm_num [SeedWeight.budget])
  have hp : 0 < c := zero_lt_one.trans_le hc
  have he : 0 ≤ SeedWeight.budget := by norm_num [SeedWeight.budget]
  have hb (z : Time) : 0 ≤ SeedWeight.budget * z.val := mul_nonneg he z.property
  have h₀ (z : Time) : (Profile.energy z ^ SeedWeight.budget)⁻¹ = g z := by
    rw [Profile.energy,mul_rpow (by norm_num) (exp_pos _).le,rpow_def_of_pos (exp_pos _),
      log_exp,mul_comm z.val,mul_inv,← exp_neg]
  have hh (z t : Time) (hzt : z.val ≤ t.val) : |g z-g t| ≤ 2 * dist z t := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hzt),neg_sub]
    unfold g
    rw [← mul_sub,abs_mul,abs_of_nonneg (inv_pos.mpr hp).le]
    refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hc)).trans ?_
    refine (SeedWeight.scale_change (mul_le_mul_of_nonneg_left hzt he)).trans ?_
    rw [← mul_sub]
    exact (mul_le_of_le_one_left (mul_nonneg he (sub_nonneg.mpr hzt))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (hb _)))).trans
      (mul_le_mul_of_nonneg_right (by norm_num [SeedWeight.budget]) (sub_nonneg.mpr hzt))
  refine fits_of_half (M := 2) (by norm_num) ?_ ?_
  · intro x z
    rw [← Complex.ofReal_inv,h₀,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ g z by unfold g; positivity)]
    exact (mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hc)).trans
      ((exp_le_one_iff.mpr (neg_nonpos.mpr (hb _))).trans (by norm_num))
  intro x y z t h
  rw [← Complex.ofReal_inv,← Complex.ofReal_inv,h₀,h₀,dist_eq_norm,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have hx : 0 ≤ dist x y := dist_nonneg
  have hz : 0 ≤ dist z t := dist_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show dist z t ≤ √(dist x y+dist z t) from
    le_sqrt_of_sq_le (by nlinarith)) (by norm_num : (0:ℝ) ≤ 2))
  rcases le_total z.val t.val with ht|ht
  · exact hh _ _ ht
  rw [abs_sub_comm,dist_comm]
  exact hh _ _ ht

/-- This background needs no extra smoothness assumption on its transfer banks. -/
theorem product_identifies : ∃ F : Input, Profile.Identifies F productTrace := by
  have hf := decay_fits.mul ((chart_fits.add (fits_smooth reflected_smooth)).mul velocity_fits)
  obtain ⟨F,hF⟩ := hf
  refine ⟨SeedWeight.factor * F,SeedWeight.identifies F ?_⟩
  intro x hx y hy
  have hp : (↑(y^SeedWeight.budget) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (rpow_pos_of_pos (by linarith : 0 < y) _).ne'
  rw [hF]
  dsimp only
  rw [reflected_eq,Profile.energy_variableTime hy.le,mul_inv_cancel_left₀ hp]
  exact (product_transfer (by norm_num) hx.le hy).symm

end Froissart.SeedJump
