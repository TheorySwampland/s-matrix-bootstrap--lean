module

public import Froissart.SeedSectorScalar
public import Froissart.SeedLogAngularSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular cone for the direct seed term

All estimates refer to bounded limits of positive Legendre mixtures.
For a signed later coefficient we spend only a fixed share of the earlier
coefficient. The same estimate holds for both signs, including zero.
-/

@[expose] public section

noncomputable section

open Set

namespace Froissart.SeedSector

open Rate

/-- The real divided differences of the trajectory powers. The support
of the angular argument is needed only in the zeroth identity. -/
structure Modes (P : ℕ → ℝ → ℝ) (B : ℝ) : Prop where
  zero : ∀ u ∈ Icc (-1 : ℝ) 1, P 0 u = 0
  positive : ∀ n : ℕ, PosLimit (B * n) (P n)
  dominated : ∀ n m : ℕ, 1 ≤ n →
    PosLimit (2 * ((n : ℝ) + m + 1) * B)
      (fun u => ((m : ℝ) + 1) * P n u - P (n + m) u)

/-- Before multiplication by i, the leading component is the real part. -/
structure Sector (C : ℝ) (F : ℝ → ℂ) : Prop where
  real : PosLimit C (fun u => (F u).re)
  plus : PosLimit C (fun u => 100 * (F u).re + (F u).im)
  minus : PosLimit C (fun u => 100 * (F u).re - (F u).im)

variable {P : ℕ → ℝ → ℝ} {C B a c : ℝ} {n : ℕ}
  {F G : ℝ → ℂ} {f : ℝ → ℝ}

theorem Modes.nonneg (h : Modes P B) : 0 ≤ B := by
  simpa using (h.positive 1).1

/-- A signed perturbation can be paid for by the earlier mode. The
uniform norm bound is linear in n independently of the perturbation index. -/
theorem Modes.pair (h : Modes P B) (hn : 1 ≤ n) (m : ℕ)
    (ht : ((m : ℝ) + 1) * |c| ≤ a) :
    PosLimit (5 * a * ((n : ℝ) + 1) * B) (fun u => a * P n u + c * P (n + m) u) := by
  have hB := h.nonneg
  have h₀ : |c| ≤ a := by
    linarith only [ht, mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (abs_nonneg c)]
  have ha := (abs_nonneg _).trans h₀
  have hc : 0 ≤ c + |c| := by linarith only [neg_abs_le c]
  have p₀ := (PosLimit.const (sub_nonneg.mpr ht)).mul (h.positive n)
  have p₁ := (PosLimit.const (abs_nonneg c)).mul (h.dominated n m hn)
  have p₂ := (PosLimit.const hc).mul (h.positive (n + m))
  have hsum := ((p₀.add p₁).add p₂).congr
    (g := fun u => a * P n u + c * P (n + m) u) (fun _ _ => by ring)
  refine hsum.mono ?_
  rw [Nat.cast_add]
  have hh : |c| * ((n : ℝ) + m + 1) ≤ a * ((n : ℝ) + 1) := by
    linarith only [ht, mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (n : ℝ) by positivity)]
  have hd : 0 ≤ (((m : ℝ) + 1) * |c|) * (B * n) := by positivity
  have hx := mul_le_mul_of_nonneg_right (le_abs_self c)
    (show 0 ≤ B * ((n : ℝ) + m) by positivity)
  linarith only [hx, hd, mul_le_mul_of_nonneg_right hh hB,
    mul_nonneg ha hB, mul_nonneg (abs_nonneg c) hB]

/-- The dyadic allocation is a countable positive expansion. Its identity
can be checked using any summation formula on the angular interval. -/
theorem Modes.series (h : Modes P B) (hn : 1 ≤ n) {v : ℕ → ℝ}
    (hv : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ) + 1) * |v (m + 1)| ≤ share (v 0) m)
    (hf : ∀ u ∈ Icc (-1 : ℝ) 1, HasSum (fun m => v m * P (n + m) u) (f u)) :
    PosLimit (5 * v 0 * ((n : ℝ) + 1) * B) f := by
  have hs := (((share_sum (v 0)).mul_left 5).mul_right ((n : ℝ) + 1)).mul_right B
  refine PosLimit.of_hasSum (fun m => h.pair hn (m + 1) (hv m)) hs ?_
  intro u hu
  have ht := (hasSum_nat_add_iff' 1).mpr (hf u hu)
  simp only [Finset.sum_range_one, Nat.add_zero] at ht
  have he := ((share_sum (v 0)).mul_right (P n u)).add ht
  rw [add_sub_cancel] at he
  exact he

theorem Sector.mono (h : Sector C F) (hc : C ≤ B) : Sector B F :=
  ⟨h.real.mono hc, h.plus.mono hc, h.minus.mono hc⟩

theorem Sector.congr (h : Sector C F) (he : EqOn F G (Icc (-1 : ℝ) 1)) : Sector C G :=
  ⟨h.real.congr fun _ hu => by dsimp only; rw [he hu],
   h.plus.congr fun _ hu => by dsimp only; rw [he hu],
   h.minus.congr fun _ hu => by dsimp only; rw [he hu]⟩

theorem Sector.of_test (h : ∀ τ : ℝ, |τ| ≤ 1 / 100 →
    PosLimit C (fun u => test τ (F u))) : Sector (100 * C) F := by
  have hr : PosLimit C (fun u => (F u).re) := by simpa [test] using h 0 (by norm_num)
  refine ⟨hr.mono (by linarith only [hr.1]), ?_, ?_⟩
  · refine ((PosLimit.const (by norm_num : (0 : ℝ) ≤ 100)).mul
      (h (1 / 100) (by norm_num))).congr ?_
    intro u _
    unfold test
    ring
  · refine ((PosLimit.const (by norm_num : (0 : ℝ) ≤ 100)).mul
      (h (-(1 / 100)) (by norm_num))).congr ?_
    intro u _
    unfold test
    ring

theorem Sector.add (h : Sector C F) (k : Sector B G) :
    Sector (C + B) (fun u => F u + G u) := by
  refine ⟨(h.real.add k.real).congr ?_, (h.plus.add k.plus).congr ?_,
    (h.minus.add k.minus).congr ?_⟩ <;> intro u _ <;>
    simp only [Complex.add_re, Complex.add_im] <;> ring

theorem Sector.mul (h : Sector C F) (hf : PosLimit B f) :
    Sector (B * C) (fun u => (f u : ℂ) * F u) := by
  refine ⟨(hf.mul h.real).congr ?_, (hf.mul h.plus).congr ?_, (hf.mul h.minus).congr ?_⟩ <;>
    intro u _ <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im] <;> ring

theorem Sector.bound (h : Sector C F) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ‖F u‖ ≤ 2 * C := by
  have hp := abs_le.mp (h.plus.bound hu)
  have hm := abs_le.mp (h.minus.bound hu)
  have hi : |(F u).im| ≤ C := by
    rw [abs_le]
    constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2]
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h.real.bound hu) hi)

theorem Sector.summable {U : ℕ → ℝ → ℂ} {M : ℕ → ℝ} (h : ∀ n, Sector (M n) (U n))
    (hM : Summable M) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    Summable (fun n => U n u) :=
  (hM.mul_left 2).of_norm_bounded fun n => (h n).bound hu

theorem Sector.of_hasSum {U : ℕ → ℝ → ℂ} {M : ℕ → ℝ} (h : ∀ n, Sector (M n) (U n))
    (hM : HasSum M C) (hF : ∀ u ∈ Icc (-1 : ℝ) 1, HasSum (fun n => U n u) (F u)) :
    Sector C F :=
  ⟨PosLimit.of_hasSum (fun n => (h n).real) hM (fun u hu => Complex.hasSum_re (hF u hu)),
   PosLimit.of_hasSum (fun n => (h n).plus) hM (fun u hu =>
     ((Complex.hasSum_re (hF u hu)).mul_left 100).add (Complex.hasSum_im (hF u hu))),
   PosLimit.of_hasSum (fun n => (h n).minus) hM (fun u hu =>
     ((Complex.hasSum_re (hF u hu)).mul_left 100).sub (Complex.hasSum_im (hF u hu)))⟩

theorem Sector.tsum {U : ℕ → ℝ → ℂ} {M : ℕ → ℝ} (h : ∀ n, Sector (M n) (U n))
    (hM : HasSum M C) : Sector C (fun u => ∑' n, U n u) :=
  Sector.of_hasSum h hM fun _ hu => (Sector.summable h hM.summable hu).hasSum

end Froissart.SeedSector
