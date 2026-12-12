module

public import Froissart.RateClosure
public import Froissart.RateFactor
public import Froissart.RateMoment
public import Froissart.Orthogonal
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The physical filter dominates a shifted light resolvent in every wave

Apply the exact factorization of the geometric remainder. All terms other than
the light resolvent have nonnegative Legendre projections. On `0 < x ≤ b` the
pole may be moved from `x` to `b` at a further nonnegative cost. The finite
Markov estimate then gives a single lower bound for all external degrees.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology Polynomial Interval
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- Physical transfer at a real angular coordinate. -/
def transfer (s z : ℝ) : ℝ := (s - 4) / 2 * (z - 1)

/-- Projection of the `n`-times filtered Cauchy kernel at light mass `x`. -/
def tailProjection (s : ℝ) (n l : ℕ) (x : ℝ) : ℝ :=
  pair (fun z => tail n x (transfer s z)) (legendre l)

variable {s x : ℝ}

theorem transfer_nonpos (hs : 4 < s) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    transfer s z ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hz.2])

theorem continuous_transfer (s : ℝ) : Continuous (transfer s) :=
  continuous_const.mul (continuous_id'.sub continuous_const)

theorem pair_legendre_nonneg (k l : ℕ) : 0 ≤ pair (legendre k) (legendre l) := by
  have h₀ (j : ℕ) : 0 ≤ pair (legendre j) (fun _ => 1) := by
    cases j with
    | zero => norm_num [pair, intervalIntegral.integral_const]
    | succ j =>
      have h := integral_mul_legendre_zero (1 : ℝ[X]) (n := j+1)
        (by rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (Nat.succ_pos j))
      simp only [Polynomial.eval_one, one_mul] at h
      simp [pair, h]
  have h := (PosExpansion.product k l).pair_nonneg (g := fun _ => 1) continuousOn_const h₀
  simpa only [pair, mul_one] using h

theorem PosLimit.projection_nonneg {C : ℝ} {f : ℝ → ℝ} (hf : PosLimit C f) (l : ℕ) :
    0 ≤ pair f (legendre l) :=
  hf.pair_nonneg (continuous_legendre l).continuousOn (fun k => pair_legendre_nonneg k l)

theorem continuousOn_tail (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => tail n p.1 p.2) (Ioo 0 (c-d) ×ˢ Iic 0) := by
  let K := Ioo (0 : ℝ) (c-d) ×ˢ Iic (0 : ℝ)
  have hx : ContinuousOn (fun p : ℝ × ℝ => r p.1) K :=
    r_continuousOn.comp continuousOn_fst fun _ hp => hp.1.2
  have ht : ContinuousOn (fun p : ℝ × ℝ => r p.2) K :=
    r_continuousOn.comp continuousOn_snd fun _ hp =>
      lt_of_le_of_lt hp.2 (by norm_num [c, d])
  have hlt (p : ℝ × ℝ) (hp : p ∈ K) : r p.2 < r p.1 :=
    r_strictMono (show p.2 < c - d from (lt_of_le_of_lt hp.2 hp.1.1).trans hp.1.2)
      hp.1.2 (lt_of_le_of_lt hp.2 hp.1.1)
  have h₁ (p : ℝ × ℝ) (hp : p ∈ K) : (r p.1)⁻¹ - r p.1 ≠ 0 := by
    have h := r_lt_one hp.1.2
    exact (sub_pos.mpr (h.trans ((one_lt_inv₀ (r_pos _)).mpr h))).ne'
  have h₂ (p : ℝ × ℝ) (hp : p ∈ K) : 1 - r p.2 / r p.1 ≠ 0 :=
    (sub_pos.mpr ((div_lt_one (r_pos _)).mpr (hlt p hp))).ne'
  have h₃ (p : ℝ × ℝ) (hp : p ∈ K) : 1 - r p.2 * r p.1 ≠ 0 :=
    (sub_pos.mpr ((mul_le_of_le_one_right (r_pos p.2).le (r_lt_one hp.1.2).le).trans_lt
      ((hlt p hp).trans (r_lt_one hp.1.2)))).ne'
  have hr := ht.div hx (fun p _ => (r_pos _).ne')
  have hu := ht.mul hx
  exact (continuousOn_const.div ((hx.inv₀ fun p _ => (r_pos _).ne').sub hx) h₁).mul
    (((hr.pow _).div (continuousOn_const.sub hr) h₂).sub
      ((hu.pow _).div (continuousOn_const.sub hu) h₃))

theorem tail_angular_continuous (hs : 4 < s) (hx : x ∈ Ioo 0 (c-d)) (n : ℕ) :
    ContinuousOn (fun z => tail n x (transfer s z)) (Icc (-1 : ℝ) 1) :=
  (continuousOn_tail n).comp' (f := fun z => (x, transfer s z)) (s := Icc (-1 : ℝ) 1)
    (continuousOn_const.prodMk (continuous_transfer s).continuousOn)
    fun _ hz => ⟨hx, transfer_nonpos hs hz⟩

theorem root_angular_continuous (hs : 4 < s) :
    ContinuousOn (fun z => r (transfer s z)) (Icc (-1 : ℝ) 1) :=
  r_continuousOn.comp (continuous_transfer s).continuousOn fun _ hz =>
    (transfer_nonpos hs hz).trans_lt (by norm_num [c, d])

theorem root_ratio_pow_posLimit (hs : 4 < s) (x : ℝ) (n : ℕ) :
    ∃ C, PosLimit C (fun z => (r (transfer s z) / r x) ^ n) := by
  have hp := ((root_posLimit hs).mul (PosLimit.const (inv_pos.mpr (r_pos x)).le)).pow n
  exact ⟨(r 0 * (r x)⁻¹) ^ n, by simpa only [transfer, div_eq_mul_inv] using hp⟩

theorem extra_posLimit (hs : 4 < s) (hx : x < c - d) (n : ℕ) :
    ∃ C, PosLimit C (fun z =>
      tailCoeff n x * r (transfer s z) * (1 - r (transfer s z) * r x)⁻¹) := by
  have h : r 0 * r x < 1 := (mul_le_of_le_one_right (r_pos 0).le (r_lt_one hx).le).trans_lt
    (r_lt_one (by norm_num [c, d]))
  have hg := ((root_posLimit hs).mul (PosLimit.const (r_pos x).le)).geom h
  exact ⟨_, ((PosLimit.const (tailCoeff_nonneg n x)).mul (root_posLimit hs)).mul hg⟩

/-- The positivity theorem holds for the full light support and every integer filter degree. -/
theorem tail_projection_nonneg (hs : 4 < s) (hx : x ∈ Ioo 0 (c - d)) (n l : ℕ) :
    0 ≤ tailProjection s n l x := by
  obtain ⟨_, hv⟩ := root_ratio_pow_posLimit hs x n
  obtain ⟨_, hu⟩ := physical_resolvent_posLimit hs hx.1
  obtain ⟨_, hw⟩ := extra_posLimit hs hx.2 n
  have hh := hv.mul (hu.add hw)
  exact (hh.congr (g := fun z => tail n x (transfer s z))
    (fun z hz => (tail_factor n ((transfer_nonpos hs hz).trans_lt hx.1) hx.2).symm)).projection_nonneg l

/-- Moving the pole to `b` yields a minorant for the projection, even though
the testing polynomial may change sign on the angular interval. -/
theorem tail_projection_ge (hs : 4 < s) (hx : x ∈ Ioc 0 b) (n l : ℕ) :
    pair (fun z => (r (transfer s z) / r x) ^ n * (b - transfer s z)⁻¹)
      (legendre l) ≤ tailProjection s n l x := by
  have hb : 0 < b := by norm_num [b]
  have hxc := hx.2.trans_lt (show b < c - d by norm_num [b, c, d])
  obtain ⟨_, hv⟩ := root_ratio_pow_posLimit hs x n
  obtain ⟨_, hu⟩ := physical_resolvent_posLimit hs hx.1
  obtain ⟨_, hu'⟩ := physical_resolvent_posLimit hs hb
  obtain ⟨_, hw⟩ := extra_posLimit hs hxc n
  have hh := hv.mul ((((PosLimit.const (sub_nonneg.mpr hx.2)).mul hu).mul hu').add hw)
  let f := fun z => tail n x (transfer s z)
  let g := fun z => (r (transfer s z) / r x) ^ n * (b - transfer s z)⁻¹
  have hgap := (hh.congr (g := fun z => f z - g z)
    (fun z hz => (tail_sub n ((transfer_nonpos hs hz).trans_lt hx.1) hx.2).symm)).projection_nonneg l
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := tail_angular_continuous hs ⟨hx.1, hxc⟩ n
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    (((root_angular_continuous hs).div_const (r x)).pow n).mul
      ((continuousOn_const.sub (continuous_transfer s).continuousOn).inv₀ fun z hz =>
        (sub_pos.mpr ((transfer_nonpos hs hz).trans_lt hb)).ne')
  have heq := pair_add (hf.sub hg) hg (continuous_legendre l).continuousOn
  change pair g (legendre l) ≤ pair f (legendre l)
  have he : pair f (legendre l) = pair (fun z => f z - g z) (legendre l) + pair g (legendre l) := by
    simpa only [Pi.sub_def, sub_add_cancel] using heq
  rw [he]
  exact le_add_of_nonneg_left hgap

/-- One resolvent inequality at `b` controls every point in the light strip.
The factor `1 / (s - 4)` includes the conversion to the physical transfer variable. -/
theorem tail_projection_lower {A c' : ℝ} {n : ℕ} (hs : 4 < s) (hx : x ∈ Ioc 0 b)
    (hA : 0 < A) (hc : 0 ≤ c') (hn : (n : ℝ) ≤ A ^ 2 / 4 * log s) (l : ℕ)
    (h : ∀ k : ℕ, c' * exp (-(((max l k : ℕ) : ℝ) + 1) * α s b') ≤
      1 / 2 * ∫ t in (-1 : ℝ)..1, legendre k t * legendre l t / (1 + 2*b/(s-4) - t)) :
    c' * exp (-((l : ℝ) + A * √(s * log s) + 1) * α s b') / (s - 4) * (r 0 / r b) ^ n ≤
      tailProjection s n l x := by
  let xb := 1 + 2*b/(s-4)
  let q := (r x)⁻¹ ^ n * (2 / (s - 4))
  have hd := sub_pos.mpr hs
  have hb : 0 < b := by norm_num [b]
  have hxb : 1 < xb := by unfold xb; exact lt_add_of_pos_right _ (by positivity)
  have hp := r_pos x
  have hr : r x ≤ r b := r_strictMono.monotoneOn
    (show x < c-d from hx.2.trans_lt (by norm_num [b, c, d]))
    (show b < c-d by norm_num [b, c, d]) hx.2
  have hq : 0 ≤ q := by unfold q; positivity
  have he (z : ℝ) : (r (transfer s z) / r x) ^ n * (b - transfer s z)⁻¹ =
      q * (r (transfer s z) ^ n * (xb - z)⁻¹) := by
    have het : b - transfer s z = ((s - 4) / 2) * (xb - z) := by
      unfold xb transfer
      field_simp
      ring
    rw [het, mul_inv, inv_div, div_eq_mul_inv (r _), mul_pow]
    unfold q
    ring
  have hres := resolvent_lower hs hA hc hxb hn l h
  apply le_trans _ (tail_projection_ge hs hx n l)
  simp_rw [he]
  rw [pair_smul]
  have hm : (r 0 / r b) ^ n ≤ (r 0 / r x) ^ n :=
    pow_le_pow_left₀ (div_pos (r_pos 0) (r_pos b)).le
      (div_le_div_of_nonneg_left (r_pos 0).le hp hr) n
  calc
    _ ≤ c' * exp (-((l : ℝ) + A * √(s * log s) + 1) * α s b') / (s - 4) * (r 0 / r x) ^ n :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = q * (c' * exp (-((l : ℝ) + A * √(s * log s) + 1) * α s b') * r 0 ^ n / 2) := by
      rw [div_eq_mul_inv (r 0), mul_pow]
      unfold q
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hq
      simp only [pair, transfer, xb, div_eq_mul_inv] at hres ⊢
      simpa only [mul_right_comm _ (legendre l _)] using hres

/-!
# Absorption from a positive light strip

The projection is taken after integrating over the whole light support,
with an arbitrary convex interpolation of adjacent degrees. No regularity
of the choice of degree or interpolation weight as a function of energy
is used in these real-axis inequalities.
-/

/-- Linear interpolation between two neighboring truncations. -/
def mix (n : ℕ) (θ x t : ℝ) : ℝ :=
  (1 - θ) * tail n x t + θ * tail (n+1) x t

/-- Light integral with the manuscript's `1/π` normalization. -/
def row (σ : ℝ → ℝ) (n : ℕ) (θ t : ℝ) : ℝ :=
  1 / π * ∫ x in (4 : ℝ)..18, σ x * mix n θ x t

/-- Angular projection of the light row, before crossing symmetrization. -/
def rowProjection (s : ℝ) (σ : ℝ → ℝ) (n l : ℕ) (θ : ℝ) : ℝ :=
  pair (fun z => row σ n θ (transfer s z)) (legendre l)

/-- Projection of the interpolating kernel, before integrating in `x`. -/
def mixProjection (s : ℝ) (n l : ℕ) (θ x : ℝ) : ℝ :=
  pair (fun z => mix n θ x (transfer s z)) (legendre l)

/-- The exact hypothesis on the elementary pair of polynomials and the single light pole. -/
def ResolventBound (s c' : ℝ) (l : ℕ) : Prop :=
  ∀ k : ℕ, c' * exp (-(((max l k : ℕ) : ℝ) + 1) * α s b') ≤
    1 / 2 * ∫ t in (-1 : ℝ)..1, legendre k t * legendre l t / (1 + 2*b/(s-4) - t)

variable {θ : ℝ} {σ : ℝ → ℝ}

/-- Parametric integration on a rectangle, using the closed-interval extension. -/
theorem rectangle_integral {S : Set ℝ} {u v : ℝ} {F : ℝ → ℝ → ℝ} (huv : u ≤ v)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ Icc u v)) :
    ContinuousOn (fun x => ∫ y in u..v, F x y) S := by
  let G := fun (x : S) (y : ℝ) => F x (projIcc u v huv y)
  have hG : Continuous (Function.uncurry G) :=
    hF.comp_continuous (f := fun p : S × ℝ => ((p.1 : ℝ), (projIcc u v huv p.2 : ℝ)))
      (by fun_prop) (fun p => ⟨p.1.property, (projIcc u v huv p.2).property⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG u v).congr
  intro a
  change (∫ y in u..v, G a y) = ∫ y in u..v, F a y
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le huv] at hy
  simp only [G, projIcc_of_mem huv hy]

theorem light_support {x : ℝ} (hx : x ∈ Icc (4 : ℝ) 18) : x ∈ Ioo 0 (c - d) :=
  ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (by norm_num [c, d])⟩

theorem continuousOn_mix (n : ℕ) (θ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => mix n θ p.1 p.2) (Icc 4 18 ×ˢ Iic 0) := by
  have hsub : Icc (4 : ℝ) 18 ×ˢ Iic (0 : ℝ) ⊆ Ioo 0 (c - d) ×ˢ Iic 0 :=
    fun _ hp => ⟨light_support hp.1, hp.2⟩
  exact (continuousOn_const.mul ((continuousOn_tail n).mono hsub)).add
    (continuousOn_const.mul ((continuousOn_tail (n+1)).mono hsub))

theorem continuousOn_row (hσ : ContinuousOn σ (Icc 4 18)) (n : ℕ) (θ : ℝ) :
    ContinuousOn (row σ n θ) (Iic 0) := by
  refine continuousOn_const.mul (rectangle_integral (F := fun t x => σ x * mix n θ x t)
    (by norm_num : (4 : ℝ) ≤ 18) ?_)
  let K := Iic (0 : ℝ) ×ˢ Icc (4 : ℝ) 18
  have h₁ := hσ.comp' (s := K) continuousOn_snd (fun _ hp => hp.2)
  have h₂ := (continuousOn_mix n θ).comp' (s := K) (f := fun p => (p.2, p.1))
    (continuousOn_snd.prodMk continuousOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩)
  exact h₁.mul h₂

theorem continuousOn_mixProjection (hs : 4 < s) (n l : ℕ) (θ : ℝ) :
    ContinuousOn (mixProjection s n l θ) (Icc 4 18) := by
  refine continuousOn_const.mul (rectangle_integral
    (F := fun x z => mix n θ x (transfer s z) * legendre l z)
    (by norm_num : (-1 : ℝ) ≤ 1) ?_)
  have ht : Continuous (fun p : ℝ × ℝ => transfer s p.2) :=
    (continuous_transfer s).comp continuous_snd
  let K := Icc (4 : ℝ) 18 ×ˢ Icc (-1 : ℝ) 1
  have h₁ := (continuousOn_mix n θ).comp' (s := K) (f := fun p => (p.1, transfer s p.2))
    (continuousOn_fst.prodMk ht.continuousOn) (fun _ hp => ⟨hp.1, transfer_nonpos hs hp.2⟩)
  exact h₁.mul ((continuous_legendre l).comp continuous_snd).continuousOn

theorem mixProjection_eq (hs : 4 < s) (hx : x ∈ Icc (4 : ℝ) 18) (n l : ℕ) (θ : ℝ) :
    mixProjection s n l θ x =
      (1-θ) * tailProjection s n l x + θ * tailProjection s (n+1) l x := by
  have h (k : ℕ) := tail_angular_continuous hs (light_support hx) k
  have he := pair_add (continuousOn_const.mul (h n)) (continuousOn_const.mul (h (n+1)))
    (continuous_legendre l).continuousOn (f := fun z => (1-θ) * tail n x (transfer s z))
    (h := fun z => θ * tail (n+1) x (transfer s z))
  simpa only [pair_smul, mixProjection, mix, tailProjection] using he

theorem mixProjection_nonneg (hs : 4 < s) (hx : x ∈ Icc (4 : ℝ) 18)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (n l : ℕ) : 0 ≤ mixProjection s n l θ x := by
  rw [mixProjection_eq hs hx]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hθ.2) (tail_projection_nonneg hs (light_support hx) _ _))
    (mul_nonneg hθ.1 (tail_projection_nonneg hs (light_support hx) _ _))

/-- Fubini for the full, signed-subtraction kernel integrated against the light density. -/
theorem rowProjection_eq (hs : 4 < s) (hσ : ContinuousOn σ (Icc 4 18)) (n l : ℕ) (θ : ℝ) :
    rowProjection s σ n l θ = 1 / π *
      ∫ x in (4 : ℝ)..18, σ x * mixProjection s n l θ x := by
  let F := fun z x => σ x * mix n θ x (transfer s z) * legendre l z
  let K := Icc (-1 : ℝ) 1 ×ˢ Icc (4 : ℝ) 18
  have h₁ := hσ.comp' (s := K) continuousOn_snd (fun _ hp => hp.2)
  have h₂ := (continuousOn_mix n θ).comp' (s := K) (f := fun p => (p.2, transfer s p.1))
    (continuousOn_snd.prodMk ((continuous_transfer s).comp continuous_fst).continuousOn)
    (fun _ hp => ⟨hp.2, transfer_nonpos hs hp.1⟩)
  have hF : ContinuousOn (Function.uncurry F) (Icc (-1) 1 ×ˢ Icc 4 18) :=
    (h₁.mul h₂).mul ((continuous_legendre l).comp continuous_fst).continuousOn
  have hi : IntegrableOn (Function.uncurry F) (Ι (-1) 1 ×ˢ Ι 4 18) := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (4 : ℝ) ≤ 18)]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hf (z : ℝ) :
      row σ n θ (transfer s z) * legendre l z = 1 / π * ∫ x in (4 : ℝ)..18, F z x := by
    rw [row, mul_assoc, ← intervalIntegral.integral_mul_const]
  have hg (x : ℝ) :
      σ x * mixProjection s n l θ x = 1 / 2 * ∫ z in (-1 : ℝ)..1, F z x := by
    rw [mixProjection, pair, mul_left_comm (σ x), ← intervalIntegral.integral_const_mul]
    simp only [F, mul_assoc]
  unfold rowProjection pair
  simp_rw [hf, hg]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_intervalIntegral_swap hi, mul_left_comm]

theorem rowProjection_nonneg (hs : 4 < s) (hσ : ContinuousOn σ (Icc 4 18))
    (hnn : ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x) (hθ : θ ∈ Icc (0 : ℝ) 1) (n l : ℕ) :
    0 ≤ rowProjection s σ n l θ := by
  rw [rowProjection_eq hs hσ]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num)
    fun x hx => mul_nonneg (hnn x hx) (mixProjection_nonneg hs hx hθ n l))

/-- A subinterval of the light support contributes its full length to a uniform floor. -/
theorem rowProjection_strip {u v m E : ℝ} {n l : ℕ} (hs : 4 < s)
    (hu : 4 ≤ u) (huv : u ≤ v) (hv : v ≤ 18)
    (hσ : ContinuousOn σ (Icc 4 18)) (hnn : ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x)
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x ∈ Icc u v, m ≤ σ x)
    (hE : 0 ≤ E) (hmin : ∀ x ∈ Icc u v, E ≤ mixProjection s n l θ x) :
    (v - u) * (m * E) / π ≤ rowProjection s σ n l θ := by
  let f := fun x => σ x * mixProjection s n l θ x
  have hco : ContinuousOn f (Icc 4 18) := hσ.mul (continuousOn_mixProjection hs n l θ)
  have hsub : Icc u v ⊆ Icc 4 18 := Icc_subset_Icc hu hv
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 4 18)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (hnn x (Ioc_subset_Icc_self hx))
      (mixProjection_nonneg hs (Ioc_subset_Icc_self hx) hθ _ _)
  have h₁ : (∫ _ in u..v, m * E) ≤ ∫ x in u..v, f x :=
    intervalIntegral.integral_mono_on huv intervalIntegrable_const
      ((hco.mono hsub).intervalIntegrable_of_Icc huv) fun x hx =>
        mul_le_mul (hm x hx) (hmin x hx) hE (hnn x (hsub hx))
  have h₂ := intervalIntegral.integral_mono_interval hu huv hv hpos (hco.intervalIntegrable_of_Icc (by norm_num))
  rw [rowProjection_eq hs hσ]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity : 0 ≤ 1 / π))
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact le_of_eq (by ring)

/-- The strip `[4.05,4.10]` has length `1/20`; the rest of the row is nonnegative. -/
theorem rowProjection_floor {m E : ℝ} {n l : ℕ} (hs : 4 < s)
    (hσ : ContinuousOn σ (Icc 4 18)) (hnn : ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x)
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x ∈ Icc (81 / 20 : ℝ) b, m ≤ σ x)
    (hE : 0 ≤ E) (hmin : ∀ x ∈ Icc (81 / 20 : ℝ) b, E ≤ mixProjection s n l θ x) :
    m * E / (20 * π) ≤ rowProjection s σ n l θ := by
  have h := rowProjection_strip hs (by norm_num : (4 : ℝ) ≤ 81 / 20)
    (by norm_num [b] : 81 / 20 ≤ b) (by norm_num [b]) hσ hnn hθ hm hE hmin
  apply le_trans _ h
  unfold b
  exact le_of_eq (by ring)

/-- A single bound in the external spin, with the larger degree used in the final power. -/
theorem rowProjection_lower {m A c' : ℝ} {n l : ℕ} (hs : 4 < s)
    (hσ : ContinuousOn σ (Icc 4 18)) (hnn : ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x)
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x ∈ Icc (81 / 20 : ℝ) b, m ≤ σ x)
    (hA : 0 < A) (hc : 0 ≤ c') (hn : (n : ℝ) + 1 ≤ A ^ 2 / 4 * log s)
    (h : ResolventBound s c' l) :
    m * (c' * exp (-((l : ℝ) + A * √(s * log s) + 1) * α s b') / (s - 4) *
      (r 0 / r b) ^ (n+1)) / (20 * π) ≤ rowProjection s σ n l θ := by
  have hd := sub_pos.mpr hs
  have hr := div_pos (r_pos 0) (r_pos b)
  have hb : r 0 / r b ≤ 1 := by
    rw [div_le_one (r_pos _)]
    exact r_strictMono.monotoneOn (by norm_num [c, d]) (by norm_num [b, c, d])
      (by norm_num [b])
  apply rowProjection_floor hs hσ hnn hθ hm (by positivity)
  intro x hx
  have hx' : x ∈ Ioc 0 b := ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
  have hx'' : x ∈ Icc (4 : ℝ) 18 := ⟨by linarith [hx.1], hx.2.trans (by norm_num [b])⟩
  rw [mixProjection_eq hs hx'']
  let W := c' * exp (-((l : ℝ) + A * √(s * log s) + 1) * α s b') / (s - 4)
  have hlo : W * (r 0 / r b) ^ (n+1) ≤ tailProjection s n l x := by
    apply le_trans _ (tail_projection_lower (n := n) hs hx' hA hc (by linarith) l h)
    have hW : 0 ≤ W := by unfold W; positivity
    have hpow : (r 0 / r b) ^ (n+1) ≤ (r 0 / r b) ^ n :=
      pow_le_pow_of_le_one hr.le hb n.le_succ
    exact mul_le_mul_of_nonneg_left hpow hW
  have hhi := tail_projection_lower (n := n+1) hs hx' hA hc (by simpa using hn) l h
  calc
    _ = (1-θ) * (W * (r 0 / r b) ^ (n+1)) + θ * (W * (r 0 / r b) ^ (n+1)) := by
      unfold W
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hhi hθ.1)

/-!
# Projection of the symmetric filtered row on the physical bank

The imaginary input below is pointwise in transfer. The projection uses
the original bank and the normalization of the Atlas problem. The high-energy onset is uniform over
the coupling, filter degree, interpolation, density and even spin.
-/

variable {A : Point → ℂ} {B : Bank → Point → ℂ} {n l : ℕ}

/-- The two equal contributions to the even-spin projection come from t and u. -/
theorem symmetric_row {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hl : Even l) :
    (∫ z in (-1 : ℝ)..1, (g z + g (-z)) * legendre l z) =
      2 * ∫ z in (-1 : ℝ)..1, g z * legendre l z := by
  have hg' : ContinuousOn (fun z => g (-z)) (Icc (-1 : ℝ) 1) :=
    hg.comp continuous_neg.continuousOn fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hp := (continuous_legendre l).continuousOn (s := Icc (-1 : ℝ) 1)
  have h₁ : IntervalIntegrable (fun z => g z * legendre l z) volume (-1) 1 :=
    (hg.mul hp).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable (fun z => g (-z) * legendre l z) volume (-1) 1 :=
    (hg'.mul hp).intervalIntegrable_of_Icc (by norm_num)
  have href := intervalIntegral.integral_comp_neg (fun z => g z * legendre l z)
    (a := -1) (b := 1)
  simp only [legendre_neg, hl.neg_one_pow, one_mul, neg_neg] at href
  simp only [add_mul]
  rw [intervalIntegral.integral_add h₁ h₂, href, two_mul]

/-- Compute the even-spin absorption exactly from an identity on the actual upper bank. -/
theorem partialWave_im_row (hs : 4 < s) (hl : Even l)
    (hbank : HasBankValues A B) (hσ : ContinuousOn σ (Icc 4 18))
    (hrow : ∀ t ∈ Icc (4 - s) 0,
      (upperTrace B s t).im = row σ n θ t + row σ n θ (4 - s - t)) :
    (partialWave B l s).im = √((s - 4) / s) * rowProjection s σ n l θ := by
  let g := fun z => row σ n θ (transfer s z)
  let f := fun z => upperTrace B s (transfer s z) * (legendre l z : ℂ)
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    (continuousOn_row hσ n θ).comp (continuous_transfer s).continuousOn
      (fun _ hz => transfer_nonpos hs hz)
  have hi : IntervalIntegrable f volume (-1) 1 :=
    (((continuous_upperTrace hbank hs.le).comp (continuous_transfer s)).mul
      (Complex.continuous_ofReal.comp (continuous_legendre l))).intervalIntegrable _ _
  have him : (∫ z in (-1 : ℝ)..1, f z).im =
      ∫ z in (-1 : ℝ)..1, (g z + g (-z)) * legendre l z := by
    change Complex.imCLM (∫ z in (-1 : ℝ)..1, f z) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm hi]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have ht : 4 - s ≤ transfer s z := by
      unfold transfer
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (show 0 ≤ z + 1 by linarith [hz.1])]
    have he := hrow (transfer s z) ⟨ht, transfer_nonpos hs hz⟩
    rw [show 4 - s - transfer s z = transfer s (-z) by unfold transfer; ring] at he
    change (f z).im = (g z + g (-z)) * legendre l z
    simp only [f, g, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, he]
  rw [partialWave_rescale B l hs.le]
  change ((↑(√((s - 4) / s) / 4) : ℂ) * ∫ z in (-1 : ℝ)..1, f z).im = _
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him,
    symmetric_row hg hl]
  unfold rowProjection pair
  dsimp only [g]
  ring

/-- The light-strip floor propagates to every even coefficient of the specified
bank. The fixed cost of the integer baseline is recorded in the constant. -/
theorem partialWave_im_lower {m c' R₀ : ℝ}
    (hs : 16 ≤ s) (hl : Even l)
    (hbank : HasBankValues A B) (hσ : ContinuousOn σ (Icc 4 18))
    (hnn : ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hm : 0 ≤ m) (hc : 0 ≤ c')
    (hfloor : ∀ x ∈ Icc (81 / 20 : ℝ) b, m * s ≤ σ x)
    (hn : (n : ℝ) + 1 ≤ κ * log s + R₀) (hcap : κ * log s + R₀ ≤ log s)
    (h : ResolventBound s c' l)
    (hrow : ∀ t ∈ Icc (4 - s) 0,
      (upperTrace B s t).im = row σ n θ t + row σ n θ (4 - s - t)) :
    m * c' * exp (-R₀ * φ b) / (40 * π) * s ^ (-κ * φ b) *
      exp (-((l : ℝ) + 2 * √(s * log s) + 1) * α s b') ≤ (partialWave B l s).im := by
  have hs' : 4 < s := by linarith
  have hs₀ : 0 < s := by linarith
  have hd : 0 < s - 4 := by linarith
  have hp : 1 / 2 ≤ √((s-4) / s) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hs₀]
    linarith
  have hle : m * (s - 4) ≤ m * s := mul_le_mul_of_nonneg_left (by linarith) hm
  have h₁ := rowProjection_lower (m := m * (s - 4)) (n := n) hs' hσ hnn hθ
    (fun x hx => hle.trans (hfloor x hx)) (show (0 : ℝ) < 2 by norm_num) hc
    (by linarith) h
  have h₂ := degree_floor (B := R₀) (n := n+1) hs₀ (by simpa using hn)
  let E := exp (-((l : ℝ) + 2 * √(s * log s) + 1) * α s b')
  have hE : 0 < E := exp_pos _
  have hratio := div_pos (r_pos 0) (r_pos b)
  rw [partialWave_im_row hs' hl hbank hσ hrow]
  calc
    _ = 1 / 2 * (m * (s - 4) *
        (c' * E / (s - 4) * (exp (-R₀ * φ b) * s ^ (-κ * φ b))) / (20 * π)) := by
      unfold E
      field_simp
      ring
    _ ≤ √((s-4) / s) * (m * (s - 4) *
        (c' * E / (s - 4) * (r 0 / r b) ^ (n + 1)) / (20 * π)) := by
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)

/-- A fixed contour and a pointwise density floor suffice for all even spins.
The analytic input is an absolute upper bound on the original projection.
There is no assumed absorptive partial-wave estimate. -/
theorem uniform_row (C R M R₀ : ℝ) {m c' : ℝ} (hm : 0 < m) (hc : 0 < c')
    (hres : ∀ s : ℝ, 4 < s → ∀ l : ℕ, ResolventBound s c' l) :
    ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Icc 0 R, ∀ n : ℕ, (n : ℝ) + 1 ≤ κ * log s + R₀ →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc 4 18) →
      (∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x) →
      (∀ x ∈ Icc (81 / 20 : ℝ) b, m * ε ^ 2 * s ≤ σ x) →
      ∀ (A : Point → ℂ) (B : Bank → Point → ℂ), HasBankValues A B →
      (∀ t ∈ Icc (4 - s) 0, (upperTrace B s t).im = row σ n θ t + row σ n θ (4 - s - t)) →
      ∀ l : ℕ, Even l →
      ‖partialWave B l s‖ ≤ C * ε ^ 2 * log s ^ M * s ^ (p τ - 1) * exp (-(l : ℝ) * α s τ) →
      ‖partialWave B l s‖ ^ 2 ≤ (partialWave B l s).im / 4 := by
  have hu := uniform_fixed C R M 0 2
    (show 0 < m * c' * exp (-R₀ * φ b) / (40 * π) by positivity)
  filter_upwards [hu, eventually_ge_atTop (16 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * R₀))] with s hq hs hlog
  intro ε hε n hn θ hθ σ hσ hnn hf A B hb hr l hl hupper
  have hs' : 4 < s := by linarith
  have hcap : κ * log s + R₀ ≤ log s := by
    unfold κ
    have h := log_pos (by linarith : 1 < s)
    linarith
  apply hq ε hε l (partialWave B l s) hupper
  apply le_trans _ (partialWave_im_lower hs hl hb hσ hnn hθ
    (mul_nonneg hm.le (sq_nonneg ε)) hc.le hf hn hcap (hres s hs' l) hr)
  rw [Real.rpow_zero]
  exact le_of_eq (by ring)

end Froissart.Rate
