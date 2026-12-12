module

public import Froissart.EllipseContinuation
public import Froissart.EllipseExtension
import Froissart.BoundaryEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delayed absorptive row of the original upper bank

The crossed jump is normalized by 2i. The equality with the imaginary
part uses Hermitian analyticity and the s,t transposition. Both are
applied to A on its original domain. The extension is required to agree
with A only on the overlap.
-/

@[expose] public section

noncomputable section

namespace Froissart

open Complex Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

variable {A G : Point → ℂ} {B : Bank → Point → ℂ} {T s t : ℝ}

/-- Schwarz symmetry reverses all three boundary labels. -/
theorem bank_star_real (h : HasBankValues A B)
    (hh : ∀ p ∈ domain, A (star p.1, star p.2) = star (A p))
    (hs : 4 ≤ s) (t : ℝ) (b : Bank) :
    star (B b (s, t)) = B (fun j => !(b j)) (s, t) := by
  have hp : ((s : ℂ), (t : ℂ)) ∉ domain :=
    fun hm => hm .s (by simpa [OnCut, coordinate] using hs)
  simpa using Reconstruction.conjugate_bank h hh b hp

/-- The s,t exchange preserves the third label. -/
theorem bank_swap_st (h : HasBankValues A B) (hc : ∀ p ∈ domain, A p = A (p.2, p.1))
    {p : Point} (hp : p ∉ domain) (a b c : Bool) :
    B (bankSigns a b c) p = B (bankSigns b a c) (p.2, p.1) := by
  let σ : Channel → Channel
    | .s => .t
    | .t => .s
    | .u => .u
  let φ : Point → Point := fun q => (q.2, q.1)
  have hφ : Continuous φ := continuous_snd.prodMk continuous_fst
  have hσ : Function.Surjective σ := fun j => ⟨σ j, by cases j <;> rfl⟩
  have hcoord (j : Channel) (q : Point) : coordinate j (φ q) = coordinate (σ j) q := by
    cases j
    · rfl
    · rfl
    · simp only [coordinate, φ, σ]
      ring
  have he : bankSigns a b c ∘ σ = bankSigns b a c := by funext j; cases j <;> rfl
  simpa only [he] using bank_crossing h hφ hσ hcoord hc (bankSigns a b c) hp

namespace UpperExtension

/-- The full lower bank is determined by the one upper value even where
the transfer lies on the original cut. -/
theorem lower_eq (g : UpperExtension T A G) (h : HasBankValues A B)
    (hh : ∀ p ∈ domain, A (star p.1, star p.2) = star (A p))
    (hs : 4 ≤ s) (ht : (t : ℂ) ∈ transferStrip s T) {b : Bank} (hb : b .s = false) :
    B b (s, t) = star (upperTrace B s t) := by
  let b' : Bank := fun j => !(b j)
  have h₁ : B b' (s, t) = upperTrace B s t :=
    g.bank_eq h hs ht (b := b') (by simp [b', hb])
  have h₂ := bank_star_real h hh hs t b'
  have he : (fun j => !(b' j)) = b := by funext j; simp [b']
  rw [he, h₁] at h₂
  exact h₂.symm

/-- Both t lips at the crossed pair (t,s) are the values of the original
amplitude, with opposite signs in the energy variable after permutation. -/
theorem crossed_tJump (g : UpperExtension T A G) (h : HasBankValues A B)
    (hh : ∀ p ∈ domain, A (star p.1, star p.2) = star (A p))
    (hc : ∀ p ∈ domain, A p = A (p.2, p.1))
    (hs : 4 ≤ s) (ht : (t : ℂ) ∈ transferStrip s T) (a c : Bool) :
    tJump B a c (t, s) = (2 * I) * ((upperTrace B s t).im : ℂ) := by
  have hp : ((t : ℂ), (s : ℂ)) ∉ domain :=
    fun hm => hm .t (by simpa [OnCut, coordinate] using hs)
  have hplus : B (bankSigns true a c) (s, t) = upperTrace B s t :=
    g.bank_eq h hs ht (b := bankSigns true a c) rfl
  have hminus := g.lower_eq h hh hs ht (b := bankSigns false a c) rfl
  rw [tJump, bank_swap_st h hc hp a true c, bank_swap_st h hc hp a false c, hplus, hminus]
  apply Complex.ext <;> simp <;> ring

theorem stJump_zero (g : UpperExtension T A G) (h : HasBankValues A B)
    (hh : ∀ p ∈ domain, A (star p.1, star p.2) = star (A p))
    (hc : ∀ p ∈ domain, A p = A (p.2, p.1))
    (hs : 4 ≤ s) (ht : (t : ℂ) ∈ transferStrip s T) (c : Bool) :
    stJump B c (t, s) = 0 := by
  rw [stJump, g.crossed_tJump h hh hc hs ht, g.crossed_tJump h hh hc hs ht, sub_self]

/-- All nonnegative transfer points up to the delayed cut inherit the
forward lower estimate. Only the upper boundary label is involved here. -/
theorem forward_le (g : UpperExtension T A G) (h : HasBankValues A B) (hs : 4 < s)
    (hpos : ∀ n, 0 ≤ (partialWave B n s).im) (ht : 0 ≤ t) (ht' : t < T) :
    2 / Real.sqrt ((s - 4) / s) * (partialWave B 0 s).im ≤ (upperTrace B s 0).im ∧
    (upperTrace B s 0).im ≤ (upperTrace B s t).im :=
  absorptive_transfer h hs (g.analytic h hs.le) imCLM (fun _ _ => rfl) hpos ht ht'

/-- The normalized t absorption is real and dominates the forward value
throughout the closed light strip. This is the seed input to the lower
profile estimate, including the light endpoints. -/
theorem light_strip (g : UpperExtension T A G) (h : HasBankValues A B)
    (hh : ∀ p ∈ domain, A (star p.1, star p.2) = star (A p))
    (hc : ∀ p ∈ domain, A p = A (p.2, p.1))
    (hT : 16 < T) (hs : 4 < s) (hpos : ∀ n, 0 ≤ (partialWave B n s).im)
    (ht : t ∈ Icc (4 : ℝ) 16) (a c : Bool) :
    let q := tJump B a c (t, s) / (2 * I)
    q.im = 0 ∧ (upperTrace B s 0).im ≤ q.re := by
  have h₀ : 0 ≤ t := by linarith [ht.1]
  have h₁ := ht.2.trans_lt hT
  have hstrip : (t : ℂ) ∈ transferStrip s T := by
    change (t : ℂ).re < T ∧ (4 - (s : ℂ) - t).re < T
    simpa using And.intro h₁ (by linarith : 4 - s - t < T)
  have he : tJump B a c (t, s) / (2 * I) = ((upperTrace B s t).im : ℂ) := by
    rw [g.crossed_tJump h hh hc hs.le hstrip, mul_div_cancel_left₀ _
      (mul_ne_zero two_ne_zero I_ne_zero)]
  dsimp only
  rw [he, ofReal_im, ofReal_re]
  exact ⟨rfl, (g.forward_le h hs hpos h₀ h₁).2⟩

end UpperExtension

end Froissart
