module

public import Froissart.RateLowKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Both sides of the energy reconstruction as a single transfer profile

Keep the full complex jump on the second coordinate and integrate it over
the original noncompact energy variable. The pair of smooth kernels is
below the first pole. Their normalized sum is zero beyond the heavy support.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Froissart.Cauchy Froissart.Reconstruction

namespace Froissart.Rate

def lowScale : ℂ := (π:ℂ)⁻¹ / (2 * Complex.I)

def lowIntegrand (f : ℝ → ℝ → ℝ) (y t b : ℝ) : ℂ :=
  (physicalWeight y t : ℂ)⁻¹ *
    (energyIntegrand (jumpRow f y) t b + energyIntegrand (jumpRow f y) (reflected y t) b)

def lowValue (f : ℝ → ℝ → ℝ) (y t : ℝ) : ℂ :=
  lowScale * ∫ b in Ioi (144/7:ℝ), lowIntegrand f y t b

def sumValue (f : ℝ → ℝ → ℝ) (y t : ℝ) : ℂ := highValue f y t + lowValue f y t

variable {f g : ℝ → ℝ → ℝ} {M N L b t y : ℝ}

theorem lowIntegrand_eq (f : ℝ → ℝ → ℝ) (hb : 144/7 < b) (hy : 4 ≤ y)
    (ht : t ∈ Icc (4:ℝ) 18) :
    lowIntegrand f y t b =
      (((b^3)⁻¹ : ℝ) : ℂ) * ((lowKernel (b⁻¹,t,y) : ℂ) * jumpRow f y b) := by
  have hb₀ : 0 < b := by linarith
  have hb' := Complex.ofReal_ne_zero.mpr hb₀.ne'
  have he (x : ℝ) (hx : x < b) :
      energyIntegrand (jumpRow f y) x b = (((b^3)⁻¹ : ℝ) : ℂ) *
        (((x^2 / (1-b⁻¹*x) : ℝ) : ℂ) * jumpRow f y b) := by
    have hh : 1-b⁻¹*x = (b-x)/b := by rw [inv_mul_eq_div, one_sub_div hb₀.ne']
    have hne : (b:ℂ) - x ≠ 0 := sub_ne_zero.mpr
      (fun h => hx.ne' (Complex.ofReal_injective h))
    rw [energyIntegrand, hh]
    push_cast
    field_simp
  have hu := reflected_nonpos hy ht.1
  rw [lowIntegrand, he t (by linarith [ht.2]), he (reflected y t) (by linarith)]
  simp only [lowKernel, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv]
  ring

/-- The energy integral is absolutely convergent at every physical point,
including the heavy branch points. Its value is the actual pair of second jumps. -/
theorem Spatial.low_integral (h : Spatial f M) (hd : DelayedRows (weighted f) (144/7))
    (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    IntegrableOn (lowIntegrand f y t) (Ioi (144/7:ℝ)) ∧
    (physicalWeight y t : ℂ) * lowValue f y t =
      lowScale * (twiceBank (compress (jumpRow f y)) true t +
        twiceBank (compress (jumpRow f y)) false (reflected y t)) := by
  have hr := h.regularRows.delayed hd
  have hlow (b : ℝ) (hb : 0 < b) (hb' : b ≤ 144/7) : jumpRow f y b = 0 :=
    hr.transfer_zero hb hb' y
  have h₁ := OffSpectrum.of_gap hlow (by linarith [ht.2] : t < 144/7)
  have h₂ := OffSpectrum.of_gap hlow ((reflected_nonpos hy ht.1).trans_lt (by norm_num))
  have hD : Density (compress (jumpRow f y)) (chartOrder / 2)
      (4 * chartCost M + 4 * chartCost M) := h.family.transfer_density y
  have hi := hD.integrable_of_offSpectrum h₁
  have hj := hD.integrable_of_offSpectrum h₂
  let W := fun b => energyIntegrand (jumpRow f y) t b +
    energyIntegrand (jumpRow f y) (reflected y t) b
  have hi' : IntegrableOn W (Ioi (144/7:ℝ)) :=
    (hi.add hj).mono_set (Ioi_subset_Ioi (by norm_num))
  have hcut : (∫ b in Ioi (0:ℝ), W b) = ∫ b in Ioi (144/7:ℝ), W b := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi (by norm_num)) ?_
    intro b hb
    simp only [W, energyIntegrand, hlow b hb.1 (le_of_not_gt hb.2), mul_zero, add_zero]
  refine ⟨Integrable.const_mul hi' _, ?_⟩
  have hp := Complex.ofReal_ne_zero.mpr (physicalWeight_pos hy t).ne'
  rw [hD.agree_of_offSpectrum true h₁, hD.agree_of_offSpectrum false h₂,
    hD.energy_of_offSpectrum h₁, hD.energy_of_offSpectrum h₂, ← integral_add hi hj, hcut]
  unfold lowValue lowIntegrand
  rw [integral_const_mul]
  unfold W
  field_simp

theorem Spatial.low_zero (h : Spatial f M) (hy : 20 < y) (t : ℝ) : lowValue f y t = 0 := by
  unfold lowValue
  apply mul_eq_zero_of_right
  refine setIntegral_eq_zero_of_forall_eq_zero fun b hb => ?_
  simp only [lowIntegrand, energyIntegrand, h.jump_gap (by linarith [mem_Ioi.mp hb] : 0 < b) hy,
    mul_zero, add_zero]

/-- No division by the physical discontinuity is used. The weight is strictly
positive on this whole half-strip. -/
theorem Spatial.sum_eq (h : Spatial f M) (hd : DelayedRows (weighted f) (144/7))
    (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    Froissart.transferJump (filteredBanks (weighted f)) t y =
      (physicalWeight y t : ℂ) * sumValue f y t := by
  have hy' : 0 < y := by linarith
  have hu := reflected_nonpos hy ht.1
  have ho : ¬ ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.OnCut
      (reflected y t : ℂ) := by
    simp [ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.OnCut]
    linarith
  have hi := integrable_light (h.regularRows.continuousOn hy')
  have hrefl : filteredChart (weighted f) y true (reflected y t) =
      filteredChart (weighted f) y false (reflected y t) :=
    (chartRow_agree hi ho _ _ true).trans (chartRow_agree hi ho _ _ false).symm
  rw [sumValue, mul_add, h.scaled_pair hy ht, hrefl, (h.low_integral hd hy ht).2,
    Froissart.transferJump, filteredBanks, h.family.feedback hy' t true false]
  unfold lowScale jumpRow reflected
  have hn := mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) Complex.I_ne_zero
  rw [add_div, mul_div_cancel_left₀ _ hn]
  ring

theorem weighted_sub (f g : ℝ → ℝ → ℝ) (y x : ℝ) :
    weighted (fun y x => f y x - g y x) y x = weighted f y x - weighted g y x := by
  unfold weighted damped
  ring

theorem delayed_sub (hf : DelayedRows (weighted f) (144/7))
    (hg : DelayedRows (weighted g) (144/7)) :
    DelayedRows (weighted (fun y x => f y x - g y x)) (144/7) := by
  intro b hb hb' x hx
  rw [weighted_sub, hf b hb hb' x hx, hg b hb hb' x hx, sub_zero]

theorem Spatial.chart_sub (h : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x => f y x - g y x) L) (hb : 1 ≤ b) (e : Bool) (z : ℂ) :
    filteredChart (weighted f) b e z - filteredChart (weighted g) b e z =
      filteredChart (weighted (fun y x => f y x - g y x)) b e z := by
  let q := fun y x => f y x - g y x
  have hc : light (weighted q b) + light (weighted g b) = light (weighted f b) := by
    funext x
    by_cases hx : x ∈ Icc (4:ℝ) 18 <;> simp [light,hx,q,weighted_sub]
  have hlin := (hΔ.light_regular hb).bank_add (hg.light_regular hb) e z
  change bank (light (weighted q b) + light (weighted g b)) e z =
      bank (light (weighted q b)) e z + bank (light (weighted g b)) e z at hlin
  rw [hc] at hlin
  have hm (j : ℕ) : moment (weighted q b) j =
      moment (weighted f b) j - moment (weighted g b) j := by
    have hp := continuousOn_coefficient j
    have hb' := zero_lt_one.trans_le hb
    unfold moment q
    have h₁ : IntervalIntegrable (fun x => weighted f b x * coefficient j x) volume 4 18 :=
      ((h.regularRows.continuousOn hb').mul hp).intervalIntegrable_of_Icc (by norm_num)
    have h₂ : IntervalIntegrable (fun x => weighted g b x * coefficient j x) volume 4 18 :=
      ((hg.regularRows.continuousOn hb').mul hp).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub h₁ h₂]
    simp only [weighted_sub, sub_mul]
  have hp (n : ℕ) : modes (weighted q b) n (conformal e z) =
      modes (weighted f b) n (conformal e z) - modes (weighted g b) n (conformal e z) := by
    simp only [modes,hm,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
  change filteredChart (weighted f) b e z - filteredChart (weighted g) b e z =
      filteredChart (weighted q) b e z
  simp only [filteredChart,chartRow,modeMix,hlin,hp]
  ring

theorem Spatial.jump_sub (h : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x => f y x - g y x) L) (hb : 1 ≤ b) (y : ℝ) :
    jumpRow f y b - jumpRow g y b = jumpRow (fun y x => f y x - g y x) y b := by
  unfold jumpRow Reconstruction.transferJump
  rw [sub_sub_sub_comm, h.chart_sub hg hΔ hb true y, h.chart_sub hg hΔ hb false y]

theorem Spatial.low_sub (h : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x => f y x - g y x) L) (hf : DelayedRows (weighted f) (144/7))
    (hg' : DelayedRows (weighted g) (144/7)) (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    lowValue f y t - lowValue g y t = lowValue (fun y x => f y x - g y x) y t := by
  unfold lowValue
  rw [← mul_sub, ← integral_sub (h.low_integral hf hy ht).1 (hg.low_integral hg' hy ht).1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
  have hb' : 1 ≤ b := by linarith [mem_Ioi.mp hb]
  rw [lowIntegrand_eq f hb hy ht, lowIntegrand_eq g hb hy ht,
    lowIntegrand_eq _ hb hy ht, ← h.jump_sub hg hΔ hb' y]
  ring

theorem Spatial.sum_sub (h : Spatial f M) (hg : Spatial g N)
    (hΔ : Spatial (fun y x => f y x - g y x) L) (hf : DelayedRows (weighted f) (144/7))
    (hg' : DelayedRows (weighted g) (144/7)) (hy : 4 ≤ y) (ht : t ∈ Icc (4:ℝ) 18) :
    sumValue f y t - sumValue g y t = sumValue (fun y x => f y x - g y x) y t := by
  unfold sumValue
  rw [add_sub_add_comm, h.feedback_sub hg hy ht, h.low_sub hg hΔ hf hg' hy ht]

end Froissart.Rate
