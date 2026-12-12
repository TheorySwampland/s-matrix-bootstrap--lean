module

public import Froissart.Profile
public import Froissart.Rate
public import Froissart.ScalarOperator
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The compact single-spectral term as a bounded input to the quadratic map

The real axis jump is computed before deweighting. Its support is contained
in [4, 71/4]. The inverse of the physical weight can therefore be continued
constantly in log energy past 4. The same multiplier works for compact
feedback supported up to energy 20.
-/

@[expose] public section

noncomputable section

open Real Set
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Profile

/-- Time is log(y/4). This cutoff leaves every y in [4,20] unchanged. -/
def clipTime (z : Time) : ℝ := min z.val 4

theorem clipTime_mem (z : Time) : clipTime z ∈ Icc (0 : ℝ) 4 :=
  ⟨le_min z.property (by norm_num), min_le_right _ _⟩

theorem clipTime_dist (z w : Time) : dist (clipTime z) (clipTime w) ≤ dist z w := by
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  unfold clipTime
  exact (abs_min_sub_min_le_max z.val 4 w.val 4).trans
    (max_le le_rfl (by rw [sub_self, abs_zero]; exact abs_nonneg _))

theorem clipTime_eq {y : ℝ} (hy : 4 ≤ y) (hy' : y ≤ 20) :
    clipTime (variableTime y) = log (y / 4) := by
  have hp : 0 < y := by linarith
  rw [clipTime, variableTime_val hy, min_eq_left]
  exact (Real.log_le_sub_one_of_pos (by positivity : 0 < y / 4)).trans (by linarith)

/-- Smooth representative of the inverse weight in physical log coordinates. -/
def inverseFactor (u : ℝ × ℝ) : ℝ :=
  exp (-((log 4 + u.2) * Rate.p u.1)) * (1 + u.2) ^ 2

private theorem smooth_power (x : ℝ) (hx : x ≤ 35 / 2) : ContDiffAt ℝ 1 Rate.p x := by
  have hu : (Rate.c - x) / Rate.d ∈ Ioi (1 : ℝ) := by
    rw [mem_Ioi, Rate.c, Rate.d]
    linarith
  have hr : ContDiffAt ℝ 1 (fun t ↦ (Rate.c - t) / Rate.d) x :=
    ((contDiffAt_const (c := Rate.c)).sub contDiffAt_id).div_const Rate.d
  have hφ : ContDiffAt ℝ 1 Rate.φ x := by
    rw [show Rate.φ = fun t ↦ arcosh (Rate.c / Rate.d) - arcosh ((Rate.c - t) / Rate.d)
      from funext Rate.φ_eq]
    exact (contDiffAt_const (c := arcosh (Rate.c / Rate.d))).sub
      ((Real.contDiffAt_arcosh hu).comp (g := Real.arcosh) (f := fun t ↦ (Rate.c - t) / Rate.d) x hr)
  exact (contDiffAt_const (c := Rate.q₀)).add ((contDiffAt_const (c := Rate.κ)).mul hφ)

theorem smooth_inverseFactor :
    ContDiffOn ℝ 1 inverseFactor (Icc (4 : ℝ) (35 / 2) ×ˢ Icc (0 : ℝ) 4) := by
  intro u hu
  have hp : ContDiffAt ℝ 1 (fun v : ℝ × ℝ ↦ Rate.p v.1) u :=
    (smooth_power _ hu.1.2).comp u contDiffAt_fst
  have hl : ContDiffAt ℝ 1 (fun v : ℝ × ℝ ↦ log 4 + v.2) u :=
    contDiffAt_const.add contDiffAt_snd
  have ht : ContDiffAt ℝ 1 (fun v : ℝ × ℝ ↦ 1 + v.2) u :=
    contDiffAt_const.add contDiffAt_snd
  exact ((hl.mul hp).neg.exp.mul (ht.pow 2)).contDiffWithinAt

/-- A C¹ real multiplier on this rectangle acts on the half-strip after
extending by its endpoint value. No regularity of the density is needed here. -/
theorem clipped_bounds {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc (4 : ℝ) (35 / 2) ×ˢ Icc (0 : ℝ) 4)) :
    ∃ M, Bounds eighth (fun x z ↦ (g (x.val, clipTime z) : ℂ)) M := by
  let R := Icc (4 : ℝ) (35 / 2) ×ˢ Icc (0 : ℝ) 4
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ R := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨K,hK⟩ := hg.exists_lipschitzOnWith one_ne_zero hconv hR
  obtain ⟨B,hB⟩ := hR.exists_bound_of_continuousOn hg.continuousOn
  let M : ℝ := max (K : ℝ) (B + B)
  have hK₀ : 0 ≤ (K : ℝ) := K.property
  have hM : 0 ≤ M := hK₀.trans (le_max_left _ _)
  have hmem (x : X) (z : Time) : (x.val,clipTime z) ∈ R := ⟨x.property,clipTime_mem z⟩
  have hd (a b : ℝ × ℝ) (ha : a ∈ R) (hb : b ∈ R) :
      dist (g a : ℂ) (g b : ℂ) ≤ M * dist a b ^ eighth.val := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    rcases le_total (dist a b) 1 with h|h
    · have hs : dist a b ≤ dist a b ^ eighth.val := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h eighth.property.1.le eighth.property.2.le
      exact (hK.dist_le_mul a ha b hb).trans
        (mul_le_mul (le_max_left _ _) hs dist_nonneg hM)
    exact (dist_le_norm_add_norm _ _).trans (((add_le_add (hB _ ha) (hB _ hb)).trans
      (le_max_right _ _)).trans (le_mul_of_one_le_right hM
        (Real.one_le_rpow h eighth.property.1.le)))
  refine ⟨M,⟨hM,?_,?_,?_⟩⟩
  · intro x z
    rw [Complex.norm_real]
    have hb := hB _ (hmem x z)
    exact hb.trans ((le_add_of_nonneg_right ((norm_nonneg _).trans hb)).trans (le_max_right _ _))
  · intro x x' z
    have h := hd _ _ (hmem x z) (hmem x' z)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
    exact h
  · intro x z w
    have h := hd _ _ (hmem x z) (hmem x w)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (clipTime_dist z w) eighth.property.1.le) hM)

/-- Bounded inverse of the physical weight on the compact feedback range. -/
def localInverse : Input := (clipped_bounds smooth_inverseFactor).choose_spec.pack

theorem read_localInverse (x : X) (z : Time) :
    read localInverse x z = (inverseFactor (x.val, clipTime z) : ℂ) := rfl

theorem localInverse_cancel (x : X) {y : ℝ} (hy : 4 ≤ y) (hy' : y ≤ 20) :
    (↑(y ^ Rate.p x.val * ((1 + log (y / 4))⁻¹) ^ 2) : ℂ) *
      read localInverse x (variableTime y) = 1 := by
  have hy₀ : 0 < y := by linarith
  have hl : 0 ≤ log (y / 4) :=
    log_nonneg ((one_le_div (by norm_num : (0 : ℝ) < 4)).mpr hy)
  have hn : 1 + log (y / 4) ≠ 0 := by linarith
  have hs : log 4 + log (y / 4) = log y := by
    rw [Real.log_div hy₀.ne' (by norm_num)]
    ring
  rw [read_localInverse, clipTime_eq hy hy', ← Complex.ofReal_mul, ← Complex.ofReal_one]
  apply congrArg Complex.ofReal
  dsimp only [inverseFactor]
  rw [hs, Real.exp_neg, ← Real.rpow_def_of_pos hy₀]
  have hp := (Real.rpow_pos_of_pos hy₀ (Rate.p x.val)).ne'
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hp, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hn), one_mul]

end Froissart.Profile

namespace Froissart.ScalarInput

open Profile Scalar.Window

/-- Direct computation of the normalized jump at fixed upper s. The s and u
terms cancel even at intersecting cuts because neither of their labels changes. -/
theorem jump (Z : standard.Data) (x y : ℝ) :
    transferJump (standard.trace Z) x y = (Real.pi : ℂ) * standard.density Z y := by
  have h : tJump (standard.trace Z) true false (x,y) =
      standard.lips Z true y - standard.lips Z false y := by
    simp only [Scalar.Window.trace,tJump,channelBanks,bankSigns,coordinate]
    ring
  rw [transferJump,h]
  unfold Scalar.Window.lips
  rw [(standard.regular Z).bank_jump,smul_eq_mul]
  rw [show (2 * Real.pi * Complex.I : ℂ) * standard.density Z y =
    2 * Complex.I * ((Real.pi : ℂ) * standard.density Z y) by ring]
  exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)

theorem jump_zero (Z : standard.Data) (x : ℝ) {y : ℝ} (hy : standard.stop ≤ y) :
    transferJump (standard.trace Z) x y = 0 := by
  rw [jump]
  simp only [Scalar.Window.density_eq,standard.cutoff_zero hy,mul_zero,zero_mul,
    Complex.ofReal_zero]

private def cappedEnergy (z : Time) := 4 * exp (clipTime z)

private theorem capped_density (Z : standard.Data) (z : Time) :
    standard.density Z (energy z) = standard.density Z (cappedEnergy z) := by
  rcases le_total z.val 4 with h|h
  · rw [energy,cappedEnergy,clipTime,min_eq_left h]
  have h₁ : standard.stop ≤ 4 * exp 4 := by
    linarith [stop_standard, Real.add_one_le_exp 4]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (by norm_num : (0 : ℝ) ≤ 4))
  rw [cappedEnergy,clipTime,min_eq_right h,energy]
  simp only [Scalar.Window.density_eq,standard.cutoff_zero h₁,standard.cutoff_zero h₂,
    mul_zero,zero_mul]

private theorem exp_diff (a b : ℝ) : exp a - exp b ≤ exp a * (a - b) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add,show a + (b - a) = b by ring] at h
  linarith only [h]

private theorem capped_dist (z w : Time) :
    dist (cappedEnergy z) (cappedEnergy w) ≤ 4 * exp 4 * dist z w := by
  have h (a b : Time) : cappedEnergy a - cappedEnergy b ≤ 4 * exp 4 * dist a b := by
    have hc := clipTime_dist a b
    rw [Real.dist_eq] at hc
    calc
      _ ≤ 4 * (exp (clipTime a) * (clipTime a - clipTime b)) := by
        unfold cappedEnergy
        linarith only [exp_diff (clipTime a) (clipTime b)]
      _ ≤ 4 * (exp (clipTime a) * dist a b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans hc) (Real.exp_pos _).le) (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (clipTime_mem a).2) (by norm_num)) dist_nonneg
  rw [Real.dist_eq,abs_le]
  have h' := h w z
  rw [dist_comm w z] at h'
  exact ⟨by linarith only [h'],h z w⟩

def densityCost : ℝ := 20 * (4 * exp 4) ^ eighth.val

theorem densityCost_ge : 20 ≤ densityCost := by
  have h : 1 ≤ 4 * exp 4 := by linarith [Real.add_one_le_exp 4]
  exact le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 20) (Real.one_le_rpow h eighth.property.1.le)

theorem density_bounds (Z : standard.Data) :
    Bounds eighth (fun _ z ↦ standard.density Z (energy z)) (densityCost * ‖Z‖) := by
  have hc : 0 ≤ densityCost := le_trans (by norm_num) densityCost_ge
  refine ⟨mul_nonneg hc (norm_nonneg _),?_,?_,?_⟩
  · intro _ z
    exact (standard.density_norm Z _).trans (mul_le_mul_of_nonneg_right densityCost_ge
      (norm_nonneg _))
  · intro _ _ _
    rw [dist_self]
    exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) (Real.rpow_nonneg dist_nonneg _)
  · intro _ z w
    rw [capped_density Z z,capped_density Z w]
    have hd := Real.rpow_le_rpow dist_nonneg (capped_dist z w) eighth.property.1.le
    rw [Real.mul_rpow (by positivity : 0 ≤ 4 * exp 4) dist_nonneg] at hd
    refine (standard.density_holder Z _ _).trans ?_
    change 20 * ‖Z‖ * dist (cappedEnergy z) (cappedEnergy w) ^ eighth.val ≤ _
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 20 * ‖Z‖)).trans_eq
      (by unfold densityCost; ring)

/-- The complex physical signal in the time coordinate, before deweighting. -/
def signal (Z : standard.Data) : Input := Real.pi • (density_bounds Z).pack

theorem read_signal (Z : standard.Data) (x : X) (z : Time) :
    read (signal Z) x z = (Real.pi : ℂ) * standard.density Z (energy z) := by
  change Real.pi • standard.density Z (energy z) = _
  rw [Complex.real_smul]

theorem signal_add (Z Y : standard.Data) : signal (Z + Y) = signal Z + signal Y := by
  apply read_ext
  intro x z
  change read (signal (Z + Y)) x z = read (signal Z) x z + read (signal Y) x z
  rw [read_signal, read_signal, read_signal, standard.density_add, Pi.add_apply, mul_add]

theorem signal_smul (c : ℝ) (Z : standard.Data) : signal (c • Z) = c • signal Z := by
  apply read_ext
  intro x z
  change read (signal (c • Z)) x z = c • read (signal Z) x z
  rw [read_signal, read_signal, standard.density_smul, Pi.smul_apply, Complex.real_smul,
    Complex.real_smul, mul_left_comm]

theorem signal_norm (Z : standard.Data) :
    ‖signal Z‖ ≤ Real.pi * (3 * densityCost) * ‖Z‖ := by
  rw [signal,norm_smul,Real.norm_of_nonneg Real.pi_pos.le]
  exact (mul_le_mul_of_nonneg_left (density_bounds Z).norm Real.pi_pos.le).trans_eq (by ring)

def cost : ℝ := ‖localInverse‖ * (Real.pi * (3 * densityCost))

theorem cost_nonneg : 0 ≤ cost := by
  have hd : 0 ≤ densityCost := le_trans (by norm_num) densityCost_ge
  unfold cost
  positivity

theorem product_norm (Z : standard.Data) :
    ‖localInverse * signal Z‖ ≤ cost * ‖Z‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (signal_norm Z)
    (norm_nonneg localInverse)).trans_eq (by unfold cost; ring))

/-- The actual linear term required by Model.Trial. -/
def U : standard.Data →L[ℝ] Profile.Input :=
  LinearMap.mkContinuous
    { toFun := fun Z ↦ localInverse * signal Z
      map_add' := fun Z Y ↦ by rw [signal_add, mul_add]
      map_smul' := fun c Z ↦ by
        change localInverse * signal (c • Z) = c • (localInverse * signal Z)
        rw [signal_smul, mul_smul_comm] }
    cost product_norm

theorem U_apply (Z : standard.Data) : U Z = localInverse * signal Z := rfl

theorem U_norm : ‖U‖ ≤ cost := U.opNorm_le_bound cost_nonneg product_norm

theorem read_U (Z : standard.Data) (x : X) (z : Time) :
    read (U Z) x z = read localInverse x z * transferJump (standard.trace Z) x (energy z) := by
  rw [U_apply]
  change read localInverse x z * read (signal Z) x z = _
  rw [read_signal,jump]

/-- No restriction on x beyond its closed window. Equality includes y = 4
and the full unbounded high energy range. -/
theorem weighted_U (Z : standard.Data) (x : X) {y : ℝ} (hy : 4 ≤ y) :
    (↑(y ^ Rate.p x.val * ((1 + log (y / 4))⁻¹) ^ 2) : ℂ) * read (U Z) x (variableTime y) =
      transferJump (standard.trace Z) x y := by
  rw [read_U, energy_variableTime hy]
  rcases le_or_gt y 20 with h|h
  · rw [← mul_assoc, localInverse_cancel x hy h,one_mul]
  rw [jump_zero Z x (stop_standard.le.trans (by linarith : (18:ℝ) ≤ y)),mul_zero,mul_zero]

end Froissart.ScalarInput
