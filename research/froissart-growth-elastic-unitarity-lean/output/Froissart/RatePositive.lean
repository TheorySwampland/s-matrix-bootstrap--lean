/-
Finite-sum closure adapted from lean-102, ScalarHull/LegendrePositive.lean,
with mixed parity, arbitrary finite support, and the Atlas 61 polynomial.
The multiplication input is TauCeti.legP_mul_legP, Apache-2.0.
-/
module

public import Froissart.RateMarkov
public import Froissart.RateApprox
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues
public import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Linearization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite mixtures for the Picard approximation

Positive mixtures are closed under products by the Ferrers–Adams formula.
The Picard recurrence only uses the constant and linear polynomial, addition
and multiplication, so no infinite-series positivity argument is required.
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

variable {f g : ℝ → ℝ}

theorem PosExpansion.basic (k : ℕ) : PosExpansion (legendre k) :=
  ⟨{k}, fun _ => 1, fun _ _ => zero_le_one, fun z => by simp⟩

theorem PosExpansion.smul (hf : PosExpansion f) {u : ℝ} (hu : 0 ≤ u) :
    PosExpansion (fun z => u * f z) := by
  obtain ⟨S, w, hw, he⟩ := hf
  exact ⟨S, fun k => u * w k, fun k hk => mul_nonneg hu (hw k hk),
    fun z => by simp only [he, Finset.mul_sum, mul_assoc]⟩

theorem PosExpansion.const {u : ℝ} (hu : 0 ≤ u) : PosExpansion (fun _ => u) := by
  simpa only [legendre, Polynomial.shiftedLegendre_zero, map_one, mul_one]
    using (PosExpansion.basic 0).smul hu

theorem PosExpansion.id : PosExpansion (fun z => z) := by
  have he : legendre 1 = fun z => z := by
    funext z
    rw [legendre, Polynomial.shiftedLegendre_one, map_sub, map_mul, map_one,
      map_ofNat, Polynomial.aeval_X]
    ring
  rw [← he]
  exact PosExpansion.basic 1

private theorem extend_sum {S T : Finset ℕ} (hst : S ⊆ T) (w : ℕ → ℝ) (z : ℝ) :
    ∑ k ∈ S, w k * legendre k z =
      ∑ k ∈ T, (if k ∈ S then w k else 0) * legendre k z := by
  calc
    _ = ∑ k ∈ S, (if k ∈ S then w k else 0) * legendre k z :=
      sum_congr rfl fun k hk => by rw [ite_eq_left hk]
    _ = _ := sum_subset hst fun k _ hk => by rw [ite_eq_right hk, zero_mul]

theorem PosExpansion.add (hf : PosExpansion f) (hg : PosExpansion g) :
    PosExpansion (fun z => f z + g z) := by
  obtain ⟨S, v, hv, he⟩ := hf
  obtain ⟨T, w, hw, he'⟩ := hg
  refine ⟨S ∪ T, fun k => (if k ∈ S then v k else 0) + (if k ∈ T then w k else 0), ?_, ?_⟩
  · intro k _
    exact add_nonneg (by split; exact hv k ‹_›; exact le_rfl)
      (by split; exact hw k ‹_›; exact le_rfl)
  · intro z
    dsimp only
    rw [he, he', extend_sum (T := S ∪ T) subset_union_left v z,
      extend_sum (T := S ∪ T) subset_union_right w z]
    simp only [add_mul, sum_add_distrib]

theorem PosExpansion.sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, PosExpansion (F i)) : PosExpansion (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using PosExpansion.const (le_refl (0 : ℝ))
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i t)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Match the pinned `aeval` normalization to the public linearization formula. -/
theorem legendre_product (m n : ℕ) (z : ℝ) :
    legendre m z * legendre n z =
      ∑ j ∈ range (min m n + 1), (TauCeti.legendreLinearizationCoeff m n j : ℝ) *
        legendre (m + n - 2 * j) z := by
  simp only [legendre, ← Polynomial.eval_map_algebraMap, algebraMap_int_eq]
  exact TauCeti.legP_mul_legP m n z

theorem PosExpansion.product (m n : ℕ) :
    PosExpansion (fun z => legendre m z * legendre n z) := by
  simp only [legendre_product]
  apply PosExpansion.sum
  intro j _
  apply (PosExpansion.basic _).smul
  rw [TauCeti.legendreLinearizationCoeff_def]
  positivity

theorem PosExpansion.mul (hf : PosExpansion f) (hg : PosExpansion g) :
    PosExpansion (fun z => f z * g z) := by
  obtain ⟨S, v, hv, he⟩ := hf
  obtain ⟨T, w, hw, he'⟩ := hg
  simp only [he, he', sum_mul, mul_sum]
  apply PosExpansion.sum
  intro j hj
  apply PosExpansion.sum
  intro i hi
  have h := (PosExpansion.product i j).smul (mul_nonneg (hv i hi) (hw j hj))
  simpa only [mul_mul_mul_comm (v i) (w j)] using h

theorem PosExpansion.pow (hf : PosExpansion f) (n : ℕ) :
    PosExpansion (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using PosExpansion.const (zero_le_one : (0 : ℝ) ≤ 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem approx_positive {s : ℝ} (hs : 4 < s) (m : ℕ) : PosExpansion (approx s m) := by
  induction m with
  | zero => exact PosExpansion.const le_rfl
  | succ m ih =>
    have h₁ := (PosExpansion.id.smul (β_pos hs).le).mul ih
    have h₂ := (ih.pow 2).smul (a_pos hs).le
    exact ((PosExpansion.const (a_pos hs).le).add h₁).add h₂

end Froissart.Rate
