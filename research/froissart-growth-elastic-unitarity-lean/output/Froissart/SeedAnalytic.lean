module

public import Froissart.SeedWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Composition on compact parts of closed faces

The Lipschitz estimate needs no convexity of the compact set or of the
holomorphy domain. A thickening supplies the balls for Schwarz's lemma.
-/

@[expose] public section

noncomputable section

namespace Froissart.CompactHolder

open Set Metric

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {μ : ℝ} {s : Set X}

theorem prodMk {f : X → Y} {g : X → Z} (hf : CompactHolder μ s f)
    (hg : CompactHolder μ s g) : CompactHolder μ s (fun x => (f x,g x)) := by
  intro K hs hK
  obtain ⟨C,hC,hf⟩ := hf K hs hK
  obtain ⟨D,hD,hg⟩ := hg K hs hK
  refine ⟨max C D,le_max_of_le_left hC,fun x hx y hy => ?_⟩
  rw [Prod.dist_eq]
  exact max_le
    ((hf x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg dist_nonneg _)))
    ((hg x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _)))

theorem sub {f g : X → ℂ} (hf : CompactHolder μ s f) (hg : CompactHolder μ s g) :
    CompactHolder μ s (fun x => f x - g x) := by
  intro K hs hK
  obtain ⟨C,hC,hf⟩ := hf K hs hK
  obtain ⟨D,hD,hg⟩ := hg K hs hK
  refine ⟨C+D,add_nonneg hC hD,fun x hx y hy => ?_⟩
  rw [add_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (hf x hx y hy) (hg x hx y hy))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {t : Set E} {B : E → ℂ}

theorem lipschitz_on_compact (ht : IsOpen t) (hd : DifferentiableOn ℂ B t)
    {K : Set E} (hk : IsCompact K) (hkt : K ⊆ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, dist (B x) (B y) ≤ C * dist x y := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨r,hr,he⟩ := hk.exists_cthickening_subset_open ht hkt
  have hd' := hd.mono he
  obtain ⟨M,hM⟩ := (hk.cthickening (r := r)).exists_bound_of_continuousOn hd'.continuousOn
  have hm (x : E) (hx : x ∈ K) : ‖B x‖ ≤ |M| :=
    (hM x (closedBall_subset_cthickening hx r (mem_closedBall_self hr.le))).trans (le_abs_self _)
  refine ⟨2*|M|/r,by positivity,?_⟩
  intro x hx y hy
  rcases lt_or_ge (dist x y) r with h|h
  · have hs : ball y r ⊆ cthickening r K :=
      ball_subset_closedBall.trans (closedBall_subset_cthickening hy r)
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd'.mono hs) _ (mem_ball.mpr h)
    intro w hw
    apply mem_closedBall.mpr
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add
      ((hM _ (hs hw)).trans (le_abs_self _)) (hm y hy))
  refine (dist_le_norm_add_norm _ _).trans ((add_le_add (hm x hx) (hm y hy)).trans ?_)
  rw [← two_mul]
  exact (div_mul_cancel₀ _ hr.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left h (by positivity))

theorem holomorphic {f : X → E} (hf : CompactHolder μ s f) (hμ : 0 < μ)
    (ht : IsOpen t) (hd : DifferentiableOn ℂ B t) (hm : MapsTo f s t) :
    CompactHolder μ s (B ∘ f) := by
  intro K hs hk
  obtain ⟨C,hC,hf'⟩ := hf K hs hk
  obtain ⟨L,hL,hb⟩ := lipschitz_on_compact ht hd
    (hk.image_of_continuousOn ((hf.continuousOn hμ).mono hs))
    (fun _ ⟨_,hx,e⟩ => e ▸ hm (hs hx))
  refine ⟨L*C,mul_nonneg hL hC,fun x hx y hy => ?_⟩
  rw [mul_assoc]
  exact (hb _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).trans
    (mul_le_mul_of_nonneg_left (hf' x hx y hy) hL)

end Froissart.CompactHolder
