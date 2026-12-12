module

public import Froissart.Projection
public import Froissart.RateFilter
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

section

/-!
# A square of high transfers produces the light-strip floor

On 4.05 ≤ x ≤ 4.1, restrict both inputs to [√s/40, √s/20]. This avoids
a moving logarithmic corridor. The resulting linear floor suffices for
the fixed-contour estimate. Fubini gives integrability for almost every
output; continuity of the prescribed jump then gives the bound at every
energy, with no exceptional set depending on x.
-/

open Set Real MeasureTheory Filter
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {x y s u v m V : ℝ}

/-- Identity for the lower Landau root. -/
theorem centre_sq_sub_width_sq (hx : 4 < x) (hu : 0 < u) (hv : 0 < v) :
    centre x u v ^ 2 - width x u v ^ 2 = (u - v) ^ 2 := by
  have ha := sub_pos.mpr hx
  rw [centre_eq hx, width_eq hx hu hv, mul_pow (2 / (x-4)), Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem width_le_centre (hx : 4 < x) (hu : 0 < u) (hv : 0 < v) :
    width x u v ≤ centre x u v := by
  apply le_of_sq_le_sq _ (by rw [centre_eq hx]; positivity)
  linarith [centre_sq_sub_width_sq hx hu hv, sq_nonneg (u-v)]

/-- No inverse-square-root loss inside the positive component. -/
theorem mandelstam_lower (hx : 4 < x) (hu : 0 < u) (hv : 0 < v)
    (hs : edge x u v < s) : s⁻¹ ≤ mandelstam x u v s := by
  have hw := width_pos hx hu hv
  have hc := width_le_centre hx hu hv
  rw [mandelstam, ite_eq_left hs, landauDensity]
  unfold edge at hs
  have ha : 0 < s - (centre x u v + width x u v) := sub_pos.mpr hs
  have hb : 0 < s - (centre x u v - width x u v) := by linarith
  apply inv_anti₀ (sqrt_pos.mpr (mul_pos ha hb))
  rw [sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) hb.le (by linarith)

def stripCell (s : ℝ) : Set ℝ := Icc (√s/40) (√s/20)

theorem edge_lt_on_cell (hx : x ∈ Icc (81/20:ℝ) (41/10))
    (hs : 40000 ≤ s) (hu : u ∈ stripCell s) (hv : v ∈ stripCell s) :
    edge x u v < s := by
  have hx₄ : 4 < x := by linarith [hx.1]
  have hd : 0 < x-4 := by linarith
  have hs₀ : 0 < s := by linarith
  have hu' : 0 < u := lt_of_lt_of_le (by positivity : 0 < √s/40) hu.1
  have hv' : 0 < v := lt_of_lt_of_le (by positivity : 0 < √s/40) hv.1
  have hprod : u * v ≤ s/400 := by
    refine (mul_le_mul hu.2 hv.2 hv'.le (by positivity)).trans_eq ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt hs₀.le]
    ring
  have hdv : 2*u*v/(x-4) ≤ s/10 := by
    rw [div_le_iff₀ hd]
    linarith only [hprod, mul_le_mul_of_nonneg_left hx.1 hs₀.le]
  have he : edge x u v ≤ 2 * centre x u v := by
    unfold edge
    linarith only [width_le_centre hx₄ hu' hv']
  rw [centre_eq hx₄] at he
  have hr : √s ≤ s := by
    rw [sqrt_le_iff]
    exact ⟨hs₀.le, by nlinarith⟩
  linarith only [he, hs₀, hdv, hu.2, hv.2, hr]

/-- Kinematic area and its exact normalization, for the restricted spectral measure. -/
theorem stripCell_volume (hs : 40000 ≤ s) :
    (spectrum.prod spectrum).real (stripCell s ×ˢ stripCell s) = s / 1600 := by
  have hs₀ : 0 < s := by linarith
  have hr : 200 ≤ √s := le_sqrt_of_sq_le (by linarith)
  have hj : stripCell s ⊆ Ioi 4 := fun u hu => by
    exact mem_Ioi.mpr (by linarith [hu.1])
  have hv : spectrum (stripCell s) = volume (stripCell s) := by
    rw [spectrum, Measure.restrict_apply (show MeasurableSet (stripCell s) from measurableSet_Icc),
      inter_eq_left.mpr hj]
  rw [measureReal_def, Measure.prod_prod, hv, ENNReal.toReal_mul]
  change volume.real (stripCell s) * volume.real (stripCell s) = _
  unfold stripCell
  rw [Real.volume_real_Icc_of_le (by linarith : √s / 40 ≤ √s / 20)]
  nlinarith only [Real.sq_sqrt hs₀.le]

theorem quadratic_on_cell {f : ℝ → ℂ} (hx : x ∈ Icc (81/20:ℝ) (41/10))
    (hm : 0 ≤ m)
    (hcp : ∀ u v : ℝ, 4 < u → 4 < v → 0 ≤ phasePair f (u,v))
    (hlarge : ∀ u v : ℝ, V ≤ u → V ≤ v → m * (u*v) ≤ phasePair f (u,v))
    (hs : 40000 ≤ s) (hsv : 1600 * V^2 ≤ s)
    (hi : Integrable (fun p : ℝ × ℝ => mandelstam x p.1 p.2 s * phasePair f p)
      (spectrum.prod spectrum)) :
    m / (1280000*π) * s ≤ quadratic x f s := by
  have hx₄ : 4 < x := by linarith [hx.1]
  have hs₀ : 0 < s := by linarith
  have hr : 200 ≤ √s := le_sqrt_of_sq_le (by linarith)
  have hrV : 40 * V ≤ √s := le_sqrt_of_sq_le (by nlinarith)
  let Q := fun p : ℝ × ℝ => mandelstam x p.1 p.2 s * phasePair f p
  let J := stripCell s ×ˢ stripCell s
  have hn : 0 ≤ᵐ[spectrum.prod spectrum] Q := by
    filter_upwards [ae_spectrum_pair] with p hp
    exact mul_nonneg (mandelstam_nonneg hx₄ (by linarith [hp.1]) (by linarith [hp.2]) _)
      (hcp p.1 p.2 hp.1 hp.2)
  have hq (p : ℝ × ℝ) (hp : p ∈ J) : m/1600 ≤ Q p := by
    have hl := hp.1.1
    have hr' := hp.2.1
    have hu : 0 < p.1 := by linarith
    have hv : 0 < p.2 := by linarith
    have hm' : s / 1600 ≤ p.1 * p.2 := by
      refine le_trans ?_ (mul_le_mul hl hr' (by positivity) hu.le)
      rw [div_mul_div_comm, Real.mul_self_sqrt hs₀.le]
      norm_num
    have hmul := (mul_le_mul_of_nonneg_left hm' hm).trans
      (hlarge p.1 p.2 (by linarith) (by linarith))
    have hk := mandelstam_lower hx₄ hu hv (edge_lt_on_cell hx hs hp.1 hp.2)
    calc
      _ = s⁻¹ * (m * (s/1600)) := by field_simp
      _ ≤ _ := mul_le_mul hk hmul (by positivity) (mandelstam_nonneg hx₄ hu hv _)
  have hj : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hj' : (spectrum.prod spectrum) J ≠ ⊤ := by
    intro ha
    have hv : (spectrum.prod spectrum).real J = s/1600 := stripCell_volume hs
    rw [measureReal_def, ha, ENNReal.toReal_top] at hv
    linarith
  have hb := (setIntegral_ge_of_const_le_real hj hj' hq hi.integrableOn).trans
    (setIntegral_le_integral hi hn)
  dsimp only [J] at hb
  rw [stripCell_volume hs] at hb
  have hp : 2 / π ≤ projectionFactor x := by
    have hxs : 0 < √(x*(x-4)) := by positivity
    have hxs' : √(x*(x-4)) ≤ 1 := by
      rw [sqrt_le_one]
      nlinarith [hx.1,hx.2]
    unfold projectionFactor
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_of_le_one_right pi_pos.le hxs')
  refine le_trans ?_ (mul_le_mul hp hb (by positivity) (projectionFactor_pos hx₄).le)
  exact le_of_eq (by ring)

/-- Removal of the Fubini exceptional set on a matched band. The pointwise
statement can be used at every transfer, with a different null set for each. -/
theorem matched_bound {A C : Point → ℂ} {B D : Bank → Point → ℂ} {p : ℝ}
    (ha : AnalyticBlock p A B) (hd : HasBankValues C D)
    (hp : 0 ≤ p) (hp' : p < 2) (hx : 4 < x)
    (hmatch : ∀ t : ℝ, 4 < t → (transferJump D x t).im =
      quadratic x (transferJump B x) t)
    {U : Set ℝ} (hU : IsOpen U) (hu : U ⊆ Ioi 4) {b : ℝ → ℝ} (hb : Continuous b)
    (hbound : ∀ t ∈ U, Integrable (fun p : ℝ × ℝ =>
      mandelstam x p.1 p.2 t * phasePair (transferJump B x) p) (spectrum.prod spectrum) →
      b t ≤ quadratic x (transferJump B x) t) (hs : s ∈ U) :
    b s ≤ (transferJump D x s).im := by
  have hi := (quadratic_projection hx 2 (continuous_transferJump ha.boundary hx.le).measurable
    (integrable_transferJump ha hp hp' hx le_rfl)).1
  let g (t : ℝ) := (transferJump D x t).im
  have he : (fun t => min (b t) (g t)) =ᵐ[volume.restrict U] b := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hu hi,
      ae_restrict_mem hU.measurableSet] with t h ht
    refine min_eq_left ?_
    dsimp only [g]
    rw [hmatch t (hu ht)]
    exact hbound t ht h
  have hg : Continuous g := Complex.continuous_im.comp (continuous_transferJump hd hx.le)
  have heq := Measure.eqOn_open_of_ae_eq he hU (hb.min hg).continuousOn hb.continuousOn
  exact min_eq_left_iff.mp (heq hs)

/-- A common high-transfer onset yields an all-energy floor. The exceptional
set from Fubini disappears for each fixed x by continuity of the matched jump. -/
theorem light_floor {A C : Point → ℂ} {B D : Bank → Point → ℂ} {p : ℝ}
    (ha : AnalyticBlock p A B) (hd : HasBankValues C D)
    (hp : 0 ≤ p) (hp' : p < 2) (hx : x ∈ Icc (81/20:ℝ) (41/10))
    (hm : 0 ≤ m)
    (hmatch : ∀ s : ℝ, 4 < s → (transferJump D x s).im =
      quadratic x (transferJump B x) s)
    (hcp : ∀ u v : ℝ, 4 < u → 4 < v → 0 ≤ phasePair (transferJump B x) (u,v))
    (hlarge : ∀ u v : ℝ, V ≤ u → V ≤ v → m * (u*v) ≤ phasePair (transferJump B x) (u,v))
    (hs : 40000 < s) (hsv : 1600 * V^2 < s) :
    m / (1280000*π) * s ≤ (transferJump D x s).im := by
  have hx₄ : 4 < x := by linarith [hx.1]
  have hu : Ioi (max (40000 : ℝ) (1600*V^2)) ⊆ Ioi 4 :=
    Ioi_subset_Ioi (le_trans (by norm_num : (4:ℝ) ≤ 40000) (le_max_left _ _))
  refine matched_bound ha hd hp hp' hx₄ hmatch isOpen_Ioi hu
    (b := fun t => m/(1280000*π)*t) (continuous_const.mul continuous_id') ?_ (max_lt hs hsv)
  intro t ht hi
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (mem_Ioi.mp ht)
  exact quadratic_on_cell hx hm hcp hlarge h₁.le h₂.le hi

/-- The first quadrant suffices for the sign of every omitted contribution. -/
def Quadrant (f : ℝ → ℂ) : Prop :=
  ∀ u : ℝ, 4 < u → 0 ≤ (f u).re ∧ 0 ≤ (f u).im

theorem Quadrant.pair {f : ℝ → ℂ} (hf : Quadrant f) (u v : ℝ) (hu : 4 < u) (hv : 4 < v) :
    0 ≤ phasePair f (u,v) :=
  add_nonneg (mul_nonneg (hf _ hu).1 (hf _ hv).1) (mul_nonneg (hf _ hu).2 (hf _ hv).2)

theorem Quadrant.lower {f : ℝ → ℂ} (hf : Quadrant f)
    (hu : 4 < u) (hv : 4 < v) {a b : ℝ} (hb : 0 ≤ b)
    (hu' : a ≤ (f u).re) (hv' : b ≤ (f v).re) : a*b ≤ phasePair f (u,v) :=
  (mul_le_mul hu' hv' hb (hf _ hu).1).trans
    (le_add_of_nonneg_right (mul_nonneg (hf _ hu).2 (hf _ hv).2))

def thresholdCell (δ : ℝ) : Set ℝ := Icc (4 + δ) (4 + 2*δ)

/-- The same positive component already contains the whole threshold square
at energy 22 for each x in the second light strip. -/
theorem edge_lt_on_threshold {δ : ℝ} (hx : x ∈ Icc (15:ℝ) (31/2))
    (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hu : u ∈ thresholdCell δ) (hv : v ∈ thresholdCell δ) :
    edge x u v < 2199/100 := by
  have hx₄ : 4 < x := by linarith [hx.1]
  have hu' : 0 < u := by linarith [hu.1]
  have hv' : 0 < v := by linarith [hv.1]
  have hq : 2*u*v/(x-4) ≤ 2*(201/50)*(201/50)/11 := by
    have h₁ : u ≤ 201/50 := by linarith [hu.2]
    have h₂ : v ≤ 201/50 := by linarith [hv.2]
    have h₃ : 11 ≤ x-4 := by linarith [hx.1]
    gcongr
  have he : edge x u v ≤ 2 * centre x u v := by
    unfold edge
    linarith only [width_le_centre hx₄ hu' hv']
  rw [centre_eq hx₄] at he
  linarith only [he, hq, hu.2, hv.2, hd']

theorem thresholdCell_volume {δ : ℝ} (hd : 0 < δ) :
    (spectrum.prod spectrum).real (thresholdCell δ ×ˢ thresholdCell δ) = δ^2 := by
  have hj : thresholdCell δ ⊆ Ioi 4 := fun u hu => mem_Ioi.mpr (by linarith [hu.1])
  have hv : spectrum (thresholdCell δ) = volume (thresholdCell δ) := by
    rw [spectrum, Measure.restrict_apply (show MeasurableSet (thresholdCell δ) from measurableSet_Icc),
      inter_eq_left.mpr hj]
  rw [measureReal_def, Measure.prod_prod, hv, ENNReal.toReal_mul]
  change volume.real (thresholdCell δ) * volume.real (thresholdCell δ) = _
  unfold thresholdCell
  rw [Real.volume_real_Icc_of_le (by linarith : 4 + δ ≤ 4 + 2*δ)]
  ring

theorem quadratic_on_threshold {f : ℝ → ℂ} {δ S ε c : ℝ} (hx : x ∈ Icc (15:ℝ) (31/2))
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hc : 0 ≤ c)
    (hq : Quadrant f) (hreal : ∀ u ∈ thresholdCell δ, c * ε^2 * √(u-4) ≤ (f u).re)
    (hs : s ∈ Ioo (2199/100) (2*S))
    (hi : Integrable (fun p : ℝ × ℝ => mandelstam x p.1 p.2 s * phasePair f p)
      (spectrum.prod spectrum)) :
    (c^2 * δ^3 / (14*π*S)) * ε^4 ≤ quadratic x f s := by
  have hx₄ : 4 < x := by linarith [hx.1]
  have hs₀ : 0 < s := by linarith [hs.1]
  have hS : 0 < S := by linarith [hs.2]
  let Q := fun p : ℝ × ℝ => mandelstam x p.1 p.2 s * phasePair f p
  let J := thresholdCell δ ×ˢ thresholdCell δ
  have hn : 0 ≤ᵐ[spectrum.prod spectrum] Q := by
    filter_upwards [ae_spectrum_pair] with p hp
    exact mul_nonneg (mandelstam_nonneg hx₄ (by linarith [hp.1]) (by linarith [hp.2]) _)
      (hq.pair p.1 p.2 hp.1 hp.2)
  have hb (u : ℝ) (hu : u ∈ thresholdCell δ) : c * ε^2 * √δ ≤ (f u).re := by
    refine le_trans ?_ (hreal u hu)
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith [hu.1])) (by positivity)
  have hq' (p : ℝ × ℝ) (hp : p ∈ J) : (2*S)⁻¹ * (c^2*ε^4*δ) ≤ Q p := by
    have hu : 4 < p.1 := by linarith [hp.1.1]
    have hv : 4 < p.2 := by linarith [hp.2.1]
    have hpos : 0 ≤ c * ε^2 * √δ := by positivity
    have hm := hq.lower hu hv hpos (hb _ hp.1) (hb _ hp.2)
    rw [← sq, mul_pow, Real.sq_sqrt hd.le, mul_pow, ← pow_mul] at hm
    have hk := mandelstam_lower hx₄ (by linarith : 0 < p.1) (by linarith : 0 < p.2)
      ((edge_lt_on_threshold hx hd hd' hp.1 hp.2).trans hs.1)
    exact mul_le_mul ((inv_anti₀ hs₀ hs.2.le).trans hk) hm (by positivity)
      (mandelstam_nonneg hx₄ (by linarith) (by linarith) s)
  have hj : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hj' : (spectrum.prod spectrum) J ≠ ⊤ := by
    intro ha
    have hv : (spectrum.prod spectrum).real J = δ^2 := thresholdCell_volume hd
    rw [measureReal_def, ha, ENNReal.toReal_top] at hv
    exact (sq_pos_of_pos hd).ne hv
  have hlow := (setIntegral_ge_of_const_le_real hj hj' hq' hi.integrableOn).trans
    (setIntegral_le_integral hi hn)
  dsimp only [J] at hlow
  rw [thresholdCell_volume hd] at hlow
  have hp : 1 / (7*π) ≤ projectionFactor x := by
    have hxs : 0 < √(x*(x-4)) := by positivity
    have hxs' : √(x*(x-4)) ≤ 14 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [hx.1,hx.2]⟩
    unfold projectionFactor
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hxs' pi_pos.le]
  refine le_trans ?_ (mul_le_mul hp hlow (by positivity) (projectionFactor_pos hx₄).le)
  exact le_of_eq (by ring)

theorem compact_floor {A C : Point → ℂ} {B D : Bank → Point → ℂ} {p δ S ε c : ℝ}
    (ha : AnalyticBlock p A B) (hd : HasBankValues C D)
    (hp : 0 ≤ p) (hp' : p < 2) (hx : x ∈ Icc (15:ℝ) (31/2))
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hc : 0 ≤ c)
    (hmatch : ∀ s : ℝ, 4 < s → (transferJump D x s).im =
      quadratic x (transferJump B x) s)
    (hq : Quadrant (transferJump B x))
    (hreal : ∀ u ∈ thresholdCell δ, c * ε^2 * √(u-4) ≤ (transferJump B x u).re)
    (hs : s ∈ Icc 22 S) :
    (c^2 * δ^3 / (14*π*S)) * ε^4 ≤ (transferJump D x s).im := by
  have hu : Ioo (2199/100:ℝ) (2*S) ⊆ Ioi 4 := fun t ht => mem_Ioi.mpr (by linarith [ht.1])
  exact matched_bound ha hd hp hp' (by linarith [hx.1]) hmatch isOpen_Ioo hu
    (b := fun _ => (c^2 * δ^3 / (14*π*S)) * ε^4) continuous_const
    (fun _ ht h => quadratic_on_threshold hx hδ hδ' hc hq hreal ht h)
    ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩

end Froissart

end

section

/-!
# From forward growth and an elastic transfer strip to all high-energy spins

Every jump in the assumptions is attached to the specified total function
or its correction. The filter shape and its exact boundary value remain
construction obligations. No absorptive partial-wave lower bound is assumed.
-/

open Real Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart

variable {p K R C M cB U ε s x V : ℝ} {A A' : Point → ℂ} {B D : Trace}
  {F : ℝ → Point → ℂ} {G : ℝ → Trace}

/-- A single physical absorption row, including its exact agreement on the
elastic part of the double spectral function. -/
structure FilteredRow (D : Trace) (s U : ℝ) where
  n : ℕ
  θ : ℝ
  σ : ℝ → ℝ
  degree : (n : ℝ) + 1 ≤ Rate.κ * log s + U
  mixing : θ ∈ Icc 0 1
  regular : ContinuousOn σ (Icc 4 18)
  nonneg : ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x
  light : ∀ x ∈ Ioc (4 : ℝ) 17, σ x = (transferJump D x s).im
  value : ∀ t ∈ Icc (4 - s) 0,
    (upperTrace D s t).im = Rate.row σ n θ t + Rate.row σ n θ (4 - s - t)

/-- Conditions on the family after solving the low-energy equations. -/
structure Coupled (p ε U : ℝ) (B : Trace) (A' : Point → ℂ) (D : Trace) : Prop where
  amplitude : Amplitude p A' D
  low : LowInput B D ε
  phase : ∀ x ∈ Ioc (4:ℝ) 17, Quadrant (transferJump (ε • B + D) x)
  rows : ∀ s : ℝ, 22 ≤ s → Nonempty (FilteredRow D s U)

theorem LowInput.identify (hl : LowInput B D ε) (hx : x ∈ Ioc (4:ℝ) 17) :
    ∀ t : ℝ, 4 < t → (transferJump D x t).im =
      quadratic x (transferJump (ε • B + D) x) t :=
  fun t ht => sub_eq_zero.mp (hl.matched x hx t ht)

/-- The optical theorem supplies a linear lower bound with an absolute onset
for the seed. The discarded logarithmic factor is unnecessary below. -/
theorem forward_linear (hc : 0 < cB)
    (hl : Tendsto (fun s => crossSection B s / (log s)^2) atTop (𝓝 cB)) :
    ∀ᶠ s : ℝ in atTop, cB / (32*π) * s ≤ (upperTrace B s 0).im := by
  filter_upwards [eventually_ge_atTop (16:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hl.eventually (Ici_mem_nhds (show cB/2 < cB by linarith))] with s hs hlog hcs
  have hs₀ : 0 < s := by linarith
  have hd : s/2 ≤ √(s*(s-4)) := le_sqrt_of_sq_le (by nlinarith)
  have hd₀ : 0 < √(s*(s-4)) := by linarith
  have hlog₀ : 0 < log s := by linarith
  change cB/2 ≤ crossSection B s / log s ^ 2 at hcs
  rw [crossSection, le_div_iff₀ (by positivity), le_div_iff₀ hd₀] at hcs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h₁ : cB/2 ≤ cB/2 * log s ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)
  have h₂ := (mul_le_mul h₁ hd (by positivity) (by positivity)).trans hcs
  linarith only [h₂]

/-- The mixed resolvent lower bound has no extra hypotheses at real s > 4. -/
theorem resolventBound {s : ℝ} (hs : 4 < s) (l : ℕ) :
    Rate.ResolventBound s (arcosh (201/200)) l := light_resolvent_lower hs l

def filteredConstant (c U : ℝ) : ℝ :=
  ((c/(32*π))^2/(1280000*π)) * arcosh (201/200) *
    exp (-U * Rate.φ Rate.b) / (40*π)

theorem filteredConstant_pos (hc : 0 < cB) (U : ℝ) : 0 < filteredConstant cB U := by
  have hl : 0 < arcosh (201/200) := arcosh_pos (by norm_num)
  unfold filteredConstant
  positivity

theorem Coupled.strip (h : Coupled p ε U B A' D) (ha : Amplitude p A B)
    (hp : 0 ≤ p) (hp' : p < 2) (he : 0 < ε) (hc : 0 < cB)
    (hV : 4 < V) (hx : x ∈ Icc (81/20:ℝ) Rate.b)
    (hreal : ∀ t : ℝ, V ≤ t →
      ε * (cB/(32*π)*t) ≤ (transferJump (ε • B + D) x t).re)
    (hs : 40000 < s) (hsv : 1600 * V^2 < s) :
    ((cB/(32*π))^2/(1280000*π) * ε^2) * s ≤ (transferJump D x s).im := by
  have hx' : x ∈ Ioc (4:ℝ) 17 := by
    unfold Rate.b at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hq := h.phase x hx'
  have hab := ((ha.smul ε).add h.amplitude).toAnalyticBlock
  rw [show (cB/(32*π))^2/(1280000*π) * ε^2 =
    ((cB/(32*π))^2 * ε^2)/(1280000*π) by ring]
  refine light_floor hab h.amplitude.boundary hp hp' hx (V := V)
    (by positivity) (h.low.identify hx') hq.pair ?_ hs hsv
  intro u v hu hv
  have hv' : 0 < v := by linarith
  have hm := hq.lower (hV.trans_le hu) (hV.trans_le hv) (by positivity)
    (hreal u hu) (hreal v hv)
  exact le_trans (le_of_eq (by ring)) hm

theorem Coupled.tail (h : Coupled p ε U B A' D) (ha : Amplitude p A B)
    (hp : 0 ≤ p) (hp' : p < 2) (he : 0 < ε) (hc : 0 < cB) (hV : 4 < V)
    (hreal : ∀ x ∈ Icc (81/20:ℝ) Rate.b, ∀ t : ℝ, V ≤ t →
      ε * (cB/(32*π)*t) ≤ (transferJump (ε • B + D) x t).re)
    (hs : 40000 < s) (hsv : 1600 * V^2 < s)
    (hcap : Rate.κ * log s + U ≤ log s)
    (hm : contourMass D s (ellipseScale s Rate.τ) ≤ C * ε^2 * log s ^ M * s ^ Rate.p Rate.τ) :
    TailInput D ε s C M (filteredConstant cB U) 0 2 := by
  refine ⟨hm, ?_⟩
  intro l hl
  obtain ⟨r⟩ := h.rows s (by linarith)
  have hf (x : ℝ) (hx : x ∈ Icc (81/20:ℝ) Rate.b) :
      ((cB/(32*π))^2/(1280000*π) * ε^2) * s ≤ r.σ x := by
    have hx' : x ∈ Ioc (4:ℝ) 17 := by
      unfold Rate.b at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [r.light x hx']
    exact h.strip ha hp hp' he hc hV hx (hreal x hx) hs hsv
  have hb := Rate.partialWave_im_lower (by linarith : 16 ≤ s) hl h.amplitude.boundary
    r.regular r.nonneg r.mixing
    (by positivity : 0 ≤ (cB/(32*π))^2/(1280000*π) * ε^2)
    (arcosh_pos (by norm_num : (1:ℝ) < 201/200)).le hf r.degree hcap
    (resolventBound (by linarith : 4 < s) l) r.value
  rw [Real.rpow_zero, mul_one, filteredConstant]
  exact le_trans (le_of_eq (by ring)) hb

/-- Here the common lower bound on the full feedback only compares it to
the forward seed. Its energy growth is supplied by the optical theorem. -/
theorem filtered_tail (hp : 0 ≤ p) (hp' : p < 2)
    (ha : Amplitude p A B) (hc : 0 < cB)
    (hl : Tendsto (fun s => crossSection B s / (log s)^2) atTop (𝓝 cB))
    (hf : ∀ ε ∈ Ioc 0 R, Coupled p ε U B (F ε) (G ε))
    (hreal : ∀ᶠ t : ℝ in atTop, ∀ ε ∈ Ioc 0 R, ∀ x ∈ Icc (81/20:ℝ) Rate.b,
      ε * (upperTrace B t 0).im ≤ (transferJump (ε • B + G ε) x t).re)
    (hm : ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Ioc 0 R, contourMass (G ε) s (ellipseScale s Rate.τ) ≤
      C * ε^2 * log s ^ M * s ^ Rate.p Rate.τ) :
    ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Ioc 0 R, TailInput (G ε) ε s C M (filteredConstant cB U) 0 2 := by
  obtain ⟨V,h⟩ := eventually_atTop.mp ((eventually_gt_atTop (4:ℝ)).and
    ((forward_linear hc hl).and hreal))
  have hV := (h V le_rfl).1
  filter_upwards [eventually_gt_atTop 40000, eventually_gt_atTop (1600*V^2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2*U)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 0), hm] with s hs hsv h₁ h₂ hm'
  intro ε hε
  refine (hf ε hε).tail ha hp hp' hε.1 hc hV ?_ hs hsv ?_ (hm' ε hε)
  · intro x hx t ht
    exact (mul_le_mul_of_nonneg_left (h t ht).2.1 hε.1.le).trans ((h t ht).2.2 ε hε x hx)
  · unfold Rate.κ
    linarith

/-- Conditional theorem with exactly the original existential conclusion. -/
theorem exists_of_filtered (hp : 0 ≤ p) (hp' : p < 2) (hR : 0 < R)
    (ha : Amplitude p A B) (hseed : SeedInput B K) (hc : 0 < cB)
    (hl : Tendsto (fun s => crossSection B s / (log s)^2) atTop (𝓝 cB))
    (hf : ∀ ε ∈ Ioc 0 R, Coupled p ε U B (F ε) (G ε))
    (hcompact : CompactInput B G)
    (hreal : ∀ᶠ t : ℝ in atTop, ∀ ε ∈ Ioc 0 R, ∀ x ∈ Icc (81/20:ℝ) Rate.b,
      ε * (upperTrace B t 0).im ≤ (transferJump (ε • B + G ε) x t).re)
    (hm : ∀ᶠ s : ℝ in atTop, ∀ ε ∈ Ioc 0 R, contourMass (G ε) s (ellipseScale s Rate.τ) ≤
      C * ε^2 * log s ^ M * s ^ Rate.p Rate.τ) :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper := by
  have heR : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 R :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hR))
  exact exists_of_estimates hp hp' hR (filteredConstant_pos hc U) ha hseed hc hl
    (heR.mono fun ε he => ⟨(hf ε he).amplitude, (hf ε he).low⟩) hcompact
    (filtered_tail hp hp' ha hc hl hf hreal hm)

end Froissart

end
