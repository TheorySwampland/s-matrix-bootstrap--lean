module

public import Froissart.RatePair
public import Froissart.RatePositive
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded approximation by positive Legendre mixtures

The common bound gives dominated convergence under angular projection.
The geometric-series operation uses a single diagonal sequence of finite
polynomials. In particular we do not interchange two infinite expansions.
-/

@[expose] public section

noncomputable section

open Real Set Filter Finset
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- A controlled limit of finite nonnegative Legendre expansions on the physical interval. -/
def PosLimit (C : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ C ∧ ∃ P : ℕ → ℝ → ℝ, (∀ m, PosExpansion (P m)) ∧
    (∀ m, ∀ z ∈ Icc (-1 : ℝ) 1, |P m z| ≤ C) ∧
    ∀ z ∈ Icc (-1 : ℝ) 1, Tendsto (fun m => P m z) atTop (𝓝 (f z))

variable {C B : ℝ} {f g : ℝ → ℝ}

theorem PosLimit.bound (hf : PosLimit C f) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |f z| ≤ C := by
  obtain ⟨-, _, _, hb, hl⟩ := hf
  exact le_of_tendsto' (hl z hz).abs fun m => hb m z hz

theorem PosLimit.congr (hf : PosLimit C f) (he : EqOn f g (Icc (-1 : ℝ) 1)) : PosLimit C g := by
  obtain ⟨hC, P, hp, hb, hl⟩ := hf
  exact ⟨hC, P, hp, hb, fun z hz => by rw [← he hz]; exact hl z hz⟩

theorem PosLimit.const (hC : 0 ≤ C) : PosLimit C (fun _ => C) :=
  ⟨hC, fun _ _ => C, fun _ => PosExpansion.const hC, fun _ _ _ => (abs_of_nonneg hC).le,
    fun _ _ => tendsto_const_nhds⟩

theorem PosLimit.id : PosLimit 1 (fun z => z) :=
  ⟨zero_le_one, fun _ z => z, fun _ => PosExpansion.id, fun _ _ hz => abs_le.mpr hz,
    fun _ _ => tendsto_const_nhds⟩

theorem PosLimit.add (hf : PosLimit C f) (hg : PosLimit B g) :
    PosLimit (C + B) (fun z => f z + g z) := by
  obtain ⟨hC, P, hp, hb, hl⟩ := hf
  obtain ⟨hB, Q, hq, hb', hl'⟩ := hg
  exact ⟨add_nonneg hC hB, fun m z => P m z + Q m z, fun m => (hp m).add (hq m),
    fun m z hz => (abs_add_le _ _).trans (add_le_add (hb m z hz) (hb' m z hz)),
    fun z hz => (hl z hz).add (hl' z hz)⟩

theorem PosLimit.mul (hf : PosLimit C f) (hg : PosLimit B g) :
    PosLimit (C * B) (fun z => f z * g z) := by
  obtain ⟨hC, P, hp, hb, hl⟩ := hf
  obtain ⟨hB, Q, hq, hb', hl'⟩ := hg
  exact ⟨mul_nonneg hC hB, fun m z => P m z * Q m z, fun m => (hp m).mul (hq m),
    fun m z hz => by
      rw [abs_mul]
      exact mul_le_mul (hb m z hz) (hb' m z hz) (abs_nonneg _) hC,
    fun z hz => (hl z hz).mul (hl' z hz)⟩

theorem PosLimit.pow (hf : PosLimit C f) (n : ℕ) : PosLimit (C ^ n) (fun z => f z ^ n) := by
  obtain ⟨hC, P, hp, hb, hl⟩ := hf
  exact ⟨pow_nonneg hC n, fun m z => P m z ^ n, fun m => (hp m).pow n,
    fun m z hz => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb m z hz) n,
    fun z hz => (hl z hz).pow n⟩

theorem PosLimit.geom (hf : PosLimit C f) (hC : C < 1) :
    PosLimit (1 - C)⁻¹ (fun z => (1 - f z)⁻¹) := by
  have he {x : ℝ} (hx : x < 1) (n : ℕ) :
      ∑ j ∈ Finset.range n, x ^ j = (1 - x ^ n) / (1 - x) :=
    (eq_div_iff (sub_pos.mpr hx).ne').mpr (geom_sum_mul_neg x n)
  have hle {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : f z < 1 :=
    (le_abs_self _).trans_lt ((hf.bound hz).trans_lt hC)
  obtain ⟨hC₀, P, hp, hb, hl⟩ := hf
  refine ⟨(inv_pos.mpr (sub_pos.mpr hC)).le,
    fun m z => ∑ j ∈ Finset.range m, P m z ^ j,
    fun m => PosExpansion.sum (fun j _ => (hp m).pow j), ?_, ?_⟩
  · intro m z hz
    calc
      |∑ j ∈ Finset.range m, P m z ^ j| ≤ ∑ j ∈ Finset.range m, |P m z ^ j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, C ^ j := by
        apply sum_le_sum
        intro j _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb m z hz) j
      _ = (1 - C ^ m) / (1 - C) := he hC m
      _ ≤ (1 - C)⁻¹ := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hC₀ m)) (sub_pos.mpr hC).le
  · intro z hz
    have hpz : Tendsto (fun m => P m z ^ m) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ (tendsto_pow_atTop_nhds_zero_of_lt_one hC₀ hC)
      intro m
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb m z hz) m
    have hlim := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hpz).div
      (tendsto_const_nhds.sub (hl z hz)) (sub_pos.mpr (hle hz)).ne'
    rw [sub_zero, one_div] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun m =>
      (he ((le_abs_self _).trans_lt ((hb m z hz).trans_lt hC)) m).symm

theorem PosLimit.pair_nonneg (hf : PosLimit C f) (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (h : ∀ k : ℕ, 0 ≤ pair (legendre k) g) : 0 ≤ pair f g := by
  obtain ⟨-, _, hp, hb, hl⟩ := hf
  exact ge_of_tendsto' (pair_tendsto (fun m => (hp m).continuous.continuousOn) hg hb hl)
    fun m => (hp m).pair_nonneg hg h

/-- The physical root itself, including the forward endpoint. -/
theorem root_posLimit {s : ℝ} (hs : 4 < s) :
    PosLimit (r 0) (fun z => r ((s - 4) / 2 * (z - 1))) :=
  ⟨(r_pos _).le, approx s, approx_positive hs, fun m _ hz => approx_abs_le hs m hz,
    fun _ hz => (approx_uniform hs).tendsto_at hz⟩

/-- Resolvents with any positive physical transfer are positive multipliers. -/
theorem physical_resolvent_posLimit {s x : ℝ} (hs : 4 < s) (hx : 0 < x) :
    ∃ C : ℝ, PosLimit C (fun z => (x - (s - 4) / 2 * (z - 1))⁻¹) := by
  let y := (s - 4) / 2
  have hy : 0 < y := by unfold y; linarith
  have hx' := add_pos hx hy
  have h₀ := (div_pos hy hx').le
  have h₁ : y / (x + y) < 1 := (div_lt_one hx').mpr (by linarith)
  have h := ((PosLimit.const h₀).mul PosLimit.id).geom (by rwa [mul_one])
  refine ⟨_, ((PosLimit.const (inv_pos.mpr hx').le).mul h).congr ?_⟩
  intro z _
  change (x + y)⁻¹ * (1 - y / (x + y) * z)⁻¹ = (x - y * (z - 1))⁻¹
  rw [← mul_inv]
  congr 1
  field_simp
  ring

end Froissart.Rate
