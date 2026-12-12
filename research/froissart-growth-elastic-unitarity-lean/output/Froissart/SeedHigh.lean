module

public import Froissart.SeedWitness
public import Froissart.SeedSectorWave
public import Froissart.SeedDirectBound
public import Froissart.SeedLogAngular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The direct pair on the physical angular interval

The same real transfer appears in the angular positivity proof and the
absolute integral bound. The two orientations are related by reflection
on the full closed interval. This includes their forward endpoints.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedWitness

open SeedLog Set
open SeedSector (physicalTransfer)
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

def excess (s u : ℝ) : ℝ := physicalh s (physicalTransfer ((s-4)/2) u) - 8

variable {s u : ℝ}

theorem excess_continuous (s : ℝ) : Continuous (excess s) := by
  have hr : Continuous (physicalh s) := Complex.continuous_re.comp (physicalH_continuous s)
  exact (hr.comp (show Continuous (physicalTransfer ((s-4)/2)) by
    unfold physicalTransfer; fun_prop)).sub continuous_const

theorem crossed_transfer (s u : ℝ) :
    4-s-physicalTransfer ((s-4)/2) u = physicalTransfer ((s-4)/2) (-u) := by
  unfold physicalTransfer
  ring

theorem transfer_eq (s u : ℝ) :
    transferOfCos s u = (physicalTransfer ((s-4)/2) u : ℂ) := by
  unfold transferOfCos physicalTransfer
  push_cast
  ring

theorem transfer_mem (hs : 4 ≤ s) (hu : u ∈ Icc (-1:ℝ) 1) :
    physicalTransfer ((s-4)/2) u ∈ Icc (4-s) 0 := by
  have h : 0 ≤ (s-4)/2 := by linarith
  refine ⟨?_,SeedSector.physical_nonpos h hu.2⟩
  have ht := SeedSector.physical_nonpos h (show -u ≤ 1 by linarith [hu.1])
  rw [← crossed_transfer] at ht
  linarith

theorem excess_positive (hs : onset ≤ s) : ∃ X : ℝ, Rate.PosLimit X (excess s) := by
  have hq : 0 ≤ (s-4)/2 := by linarith [onset_ge]
  obtain ⟨X,hX⟩ := angular_posLimit_of_le (L_re_eight hs) hq
  refine ⟨X,hX.congr ?_⟩
  intro u _
  dsimp only [excess]
  rw [physicalh_eq,crossed_transfer]
  simp only [physicalTransfer,sub_neg_eq_add]

theorem direct_eq (hs : onset ≤ s) (hu : u ∈ Icc (-1:ℝ) 1) :
    SeedDirect.direct ν s (transferOfCos s u) =
      SeedSector.averaged ν ((s-4)/2) (excess s) u := by
  have ht := transfer_mem (by linarith [onset_ge] : 4 ≤ s) hu
  rw [SeedSector.averaged_piece ν (by linarith [onset_ge] : 0 ≤ (s-4)/2) _ hu.2,
    transfer_eq,SeedDirect.direct_real,physicalH_phase hs ht,SeedSector.H_eq,excess,
    add_sub_cancel]

theorem pair_eq (hs : onset ≤ s) (hu : u ∈ Icc (-1:ℝ) 1) :
    pair s (transferOfCos s u) = SeedSector.averaged ν ((s-4)/2) (excess s) u +
      SeedSector.averaged ν ((s-4)/2) (excess s) (-u) := by
  have hm : -u ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have he : 4 - (s:ℂ) - transferOfCos s u = transferOfCos s ((-u : ℝ) : ℂ) := by
    unfold transferOfCos
    push_cast
    ring
  rw [pair,he,direct_eq hs hu,direct_eq hs hm]

theorem direct_sector (hs : onset ≤ s) {n : ℕ} (hn : Even n) :
    0 ≤ (SeedEllipse.wave (pair s) n s).im ∧
      |(SeedEllipse.wave (pair s) n s).re| ≤ 100*(SeedEllipse.wave (pair s) n s).im := by
  obtain ⟨X,hX⟩ := excess_positive hs
  exact SeedSector.wave_sector supported (by linarith [onset_ge] : 4 < s) hX
    (excess_continuous s).continuousOn (fun _ hu => pair_eq hs hu) hn

theorem high : ∃ M : ℝ, 0 ≤ M ∧ High M := by
  obtain ⟨C,hC,hb⟩ := SeedDirect.exists_bounds
  refine ⟨8*C,by positivity,?_⟩
  intro s hs n hn
  obtain ⟨hp,hr⟩ := direct_sector hs.le hn
  exact ⟨hp,(Complex.im_le_norm _).trans
    ((hb s hs.le).wave_pair_le (onset_ge.trans hs.le) hn),hr⟩

end Froissart.SeedWitness
