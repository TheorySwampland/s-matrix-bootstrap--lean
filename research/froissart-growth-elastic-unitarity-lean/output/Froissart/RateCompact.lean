module

public import Froissart.RateFilter
public import Froissart.Wave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The late compact interval

For bounded energy and bounded filter degree the Markov cutoff can be held
fixed. The light strip `[15, 15.5]` gives an exponential lower bound at every
spin. In the last comparison only finitely many external spins remain.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

namespace Froissart.Rate

/-- A compact interval may use a narrower square margin at a larger transfer. -/
def compactPole : ℝ := 63 / 4

def compactContour : ℝ := 399 / 100

def shortLength : ℝ := arcosh (201 / 200)

theorem shortLength_pos : 0 < shortLength := Real.arcosh_pos (by norm_num)

theorem compactPole_pos : 0 < compactPole := by norm_num [compactPole]

variable {s x H S : ℝ} {n N : ℕ}

/-- On this strip the actual light pole has a uniform short-rapidity lower bound. -/
theorem compact_pair (hs : 4 < s) (hx : x ∈ Icc (15 : ℝ) (31 / 2)) (l k : ℕ) :
    2 / (s - 4) * (shortLength * exp (-(((max l k : ℕ) : ℝ) + 1) * α s compactPole)) ≤
      pair (legendre k) (fun z => legendre l z / (x - transfer s z)) := by
  have hd := sub_pos.mpr hs
  have hx' : 0 < x := by linarith [hx.1]
  let X := 1 + 2 * x / (s - 4)
  have hX : 1 < X := by unfold X; exact lt_add_of_pos_right _ (by positivity)
  have hq : shortLength * exp (-(((max l k : ℕ) : ℝ) + 1) * α s compactPole) ≤
      qLeg (max l k) X :=
    scaled_qLeg_lower (b' := compactPole) hd hx' (by norm_num : (1 : ℝ) < 201 / 200)
      (by unfold compactPole; linarith [hx.2]) _
  have he (z : ℝ) : legendre k z * (legendre l z / (x - transfer s z)) =
      2 / (s - 4) * (legendre k z * legendre l z / (X - z)) := by
    have hden : x - transfer s z = (s - 4) / 2 * (X - z) := by
      unfold transfer X
      field_simp
      ring
    rw [hden, div_eq_mul_inv (legendre l _), mul_inv, inv_div, div_eq_mul_inv (_ * _)]
    ring
  unfold pair
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, mul_left_comm (1/2 : ℝ) (2 / (s-4)), resolvent_pair hX]
  exact mul_le_mul_of_nonneg_left (hq.trans
    (le_mul_of_one_le_left (qLeg_pos _ hX).le (legendre_step hX.le _).1)) (by positivity)

/-- Keep the light pole at its original position. The positive geometric
remainder can be dropped even under the signed Legendre test. -/
theorem tail_projection_self (hs : 4 < s) (hx : x ∈ Ioo 0 (c-d)) (n l : ℕ) :
    (r x)⁻¹ ^ n * pair (fun z => r (transfer s z) ^ n)
      (fun z => legendre l z / (x - transfer s z)) ≤ tailProjection s n l x := by
  let f := fun z => tail n x (transfer s z)
  let g := fun z => (r (transfer s z) / r x) ^ n * (x - transfer s z)⁻¹
  obtain ⟨_, hu⟩ := root_ratio_pow_posLimit hs x n
  obtain ⟨_, hv⟩ := extra_posLimit hs hx.2 n
  have hgap : 0 ≤ pair (fun z => f z - g z) (legendre l) := by
    refine PosLimit.projection_nonneg ((hu.mul hv).congr (g := fun z => f z - g z) ?_) l
    intro z hz
    dsimp only [f, g]
    rw [tail_factor n ((transfer_nonpos hs hz).trans_lt hx.1) hx.2]
    ring
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := tail_angular_continuous hs hx n
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    (((root_angular_continuous hs).div_const (r x)).pow n).mul
      ((continuousOn_const.sub (continuous_transfer s).continuousOn).inv₀ fun z hz =>
        (sub_pos.mpr ((transfer_nonpos hs hz).trans_lt hx.1)).ne')
  have heq := pair_add (hf.sub hg) hg (continuous_legendre l).continuousOn
  have he : pair f (legendre l) = pair (fun z => f z - g z) (legendre l) + pair g (legendre l) := by
    simpa only [Pi.sub_def, sub_add_cancel] using heq
  change _ ≤ pair f (legendre l)
  rw [he]
  apply le_trans _ (le_add_of_nonneg_left hgap)
  unfold pair
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  apply le_of_eq
  congr 1
  refine intervalIntegral.integral_congr fun z _ => ?_
  dsimp only [g]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  ring

/-- No loss in spin outside an explicitly enlarged ellipse. -/
theorem compact_kernel (hs : 4 < s) (hx : x ∈ Icc (15 : ℝ) (31 / 2))
    (hH : 0 < H) (hn : 4 * s * n ≤ H ^ 2) (l : ℕ) :
    shortLength * exp (-((l : ℝ) + H + 1) * α s compactPole) / (s - 4) * r 0 ^ n ≤
      tailProjection s n l x := by
  have hd := sub_pos.mpr hs
  have hx' : x ∈ Ioo 0 (c-d) := ⟨by linarith [hx.1], by unfold c d; linarith [hx.2]⟩
  let g := fun z => legendre l z / (x - transfer s z)
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    (continuous_legendre _).continuousOn.div
      (continuousOn_const.sub (continuous_transfer s).continuousOn)
        fun z hz => (sub_pos.mpr ((transfer_nonpos hs hz).trans_lt hx'.1)).ne'
  let F := 2 / (s - 4) * (shortLength * exp (-((l : ℝ) + H + 1) * α s compactPole))
  have hα := α_nonneg hs compactPole_pos.le
  have hL := shortLength_pos
  have hF : 0 ≤ F := by unfold F; positivity
  have hnng (k : ℕ) : 0 ≤ pair (legendre k) g := (by positivity :
      0 ≤ 2/(s-4) * (shortLength * exp (-(((max l k : ℕ) : ℝ) + 1) * α s compactPole))).trans
        (compact_pair hs hx l k)
  have hlo (k : ℕ) (hk : (k : ℝ) ≤ H) : F ≤ pair (legendre k) g := by
    apply le_trans _ (compact_pair hs hx l k)
    have hmax : ((max l k : ℕ) : ℝ) ≤ (l : ℝ) + H := by
      rw [Nat.cast_max]
      exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    unfold F
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hmax]) hα)) hL.le) (by positivity)
  have hbound := moment_lower hs hH hF hn hg hnng hlo
  have hp := (one_lt_inv₀ (r_pos x)).mpr (r_lt_one hx'.2)
  apply le_trans _ (tail_projection_self hs hx' n l)
  calc
    _ = F * r 0 ^ n / 2 := by unfold F; ring
    _ ≤ _ := hbound.trans (le_mul_of_one_le_left
      ((by have := r_pos 0; positivity : 0 ≤ F * r 0 ^ n / 2).trans hbound)
        (one_le_pow₀ hp.le))

/-- One cutoff and coefficient for every degree in a bounded range. -/
def cutoff (S : ℝ) (N : ℕ) : ℝ := 2 * √(S * (N + 1))

def compactConstant (S : ℝ) (N : ℕ) : ℝ :=
  shortLength * exp (-(cutoff S N + 1) * α 22 compactPole) / (S - 4) * r 0 ^ N

theorem compactConstant_pos (hS : 22 ≤ S) (N : ℕ) : 0 < compactConstant S N := by
  have h := shortLength_pos
  have h₁ : 0 < S - 4 := by linarith
  have hr := r_pos 0
  unfold compactConstant
  positivity

theorem compact_tail (hs : s ∈ Icc 22 S) (hx : x ∈ Icc (15 : ℝ) (31 / 2))
    (hn : n ≤ N) (l : ℕ) :
    compactConstant S N * exp (-(l : ℝ) * α s compactPole) ≤ tailProjection s n l x := by
  have hs' : 4 < s := by linarith [hs.1]
  have hd := sub_pos.mpr hs'
  have hS := hs.1.trans hs.2
  have hS' : 0 < S := by linarith
  have hH : 0 < cutoff S N := by unfold cutoff; positivity
  have hcut : 4 * s * n ≤ cutoff S N ^ 2 := by
    rw [cutoff, mul_pow, Real.sq_sqrt (by positivity)]
    have h₀ : (n : ℝ) ≤ N + 1 := by exact_mod_cast Nat.le_succ_of_le hn
    linarith only [mul_le_mul hs.2 h₀ (Nat.cast_nonneg n) hS'.le]
  have hα : α s compactPole ≤ α 22 compactPole := by
    have h₀ := compactPole_pos
    rw [α, α, Real.arcosh_le_arcosh (by positivity) (by norm_num [compactPole])]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by linarith [hs.1]))
  have hpow := pow_le_pow_of_le_one (r_pos 0).le
    (r_lt_one (t := 0) (by norm_num [c, d])).le hn
  have hL := shortLength_pos
  have hr := r_pos 0
  apply le_trans _ (compact_kernel hs' hx hH hcut l)
  have hE : exp (-(cutoff S N + 1) * α 22 compactPole) ≤
      exp (-(cutoff S N + 1) * α s compactPole) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hα (by linarith))
  rw [show -((l : ℝ) + cutoff S N + 1) * α s compactPole =
      -(cutoff S N + 1) * α s compactPole + -(l : ℝ) * α s compactPole by ring, exp_add]
  unfold compactConstant
  calc
    _ ≤ shortLength * exp (-(cutoff S N + 1) * α s compactPole) /
        (s - 4) * r 0 ^ n * exp (-(l : ℝ) * α s compactPole) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply mul_le_mul _ hpow (pow_nonneg hr.le _) (by positivity)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hE hL.le) hd
        (by linarith [hs.2])
    _ = _ := by ring

/-- The adjacent-degree interpolation retains one common floor. -/
theorem compact_row {θ m : ℝ} {σ : ℝ → ℝ} (hs : s ∈ Icc 22 S)
    (hn : n + 1 ≤ N) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hσ : ContinuousOn σ (Icc 4 18)) (hnn : ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x)
    (hm : ∀ x ∈ Icc (15 : ℝ) (31/2), m ≤ σ x) (l : ℕ) :
    m * (compactConstant S N * exp (-(l : ℝ) * α s compactPole)) / (2 * π) ≤
      rowProjection s σ n l θ := by
  have hs' : 4 < s := by linarith [hs.1]
  have hC := compactConstant_pos (hs.1.trans hs.2) N
  let E := compactConstant S N * exp (-(l : ℝ) * α s compactPole)
  have hlow (x : ℝ) (hx : x ∈ Icc (15 : ℝ) (31/2)) : E ≤ mixProjection s n l θ x := by
    have hx' : x ∈ Icc (4 : ℝ) 18 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [mixProjection_eq hs' hx']
    calc
      E = (1-θ)*E + θ*E := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (compact_tail hs hx (Nat.le_of_succ_le hn) l)
          (sub_nonneg.mpr hθ.2))
        (mul_le_mul_of_nonneg_left (compact_tail hs hx hn l) hθ.1)
  have hi := rowProjection_strip hs' (by norm_num : (4 : ℝ) ≤ 15)
    (by norm_num : (15 : ℝ) ≤ 31 / 2) (by norm_num) hσ hnn hθ hm
    (show 0 ≤ E by unfold E; positivity) hlow
  apply le_trans _ hi
  unfold E
  exact le_of_eq (by ring)

theorem compact_α_strict (hs : 4 < s) : α s compactPole < 2 * α s compactContour := by
  have ht : 0 ≤ compactContour := by norm_num [compactContour]
  have ha := α_nonneg hs ht
  apply Real.cosh_strictMonoOn.lt_iff_lt (α_nonneg hs compactPole_pos.le)
    (show 0 ≤ 2 * α s compactContour by positivity) |>.mp
  rw [cosh_α hs compactPole_pos.le, cosh_two_mul, Real.sinh_sq, cosh_α hs ht]
  have hq : 2 * compactPole / (s - 4) < 4 * (2 * compactContour / (s - 4)) := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num [compactPole, compactContour]) (sub_pos.mpr hs)
  nlinarith [sq_nonneg (2 * compactContour / (s - 4))]

theorem α_continuousOn {u : ℝ} (hu : 0 ≤ u) :
    ContinuousOn (fun s => α s u) (Icc 22 S) := by
  have hden (s : ℝ) (hs : s ∈ Icc 22 S) : 0 < s - 4 := by linarith [hs.1]
  have h₁ : ContinuousOn (fun s : ℝ => 1 + 2 * u / (s - 4)) (Icc 22 S) :=
    continuousOn_const.add (continuousOn_const.div
      ((continuousOn_id' _).sub continuousOn_const) (fun x hx => (hden x hx).ne'))
  exact Real.continuousOn_arcosh.comp' h₁ fun x hx =>
    le_add_of_nonneg_right (div_nonneg (by positivity) (hden x hx).le)

theorem compact_α_gap (hS : 22 ≤ S) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc 22 S, α s compactPole + η ≤ 2 * α s compactContour := by
  have hc := α_continuousOn (S := S) (show 0 ≤ compactContour by norm_num [compactContour])
  have hp := α_continuousOn (S := S) compactPole_pos.le
  have h : ContinuousOn (fun s => 2 * α s compactContour - α s compactPole) (Icc 22 S) :=
    (continuousOn_const.mul hc).sub hp
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hS) h
  refine ⟨2 * α s₀ compactContour - α s₀ compactPole,
    sub_pos.mpr (compact_α_strict (s := s₀) (by linarith [hs₀.1])), ?_⟩
  intro s hs
  have hh : 2 * α s₀ compactContour - α s₀ compactPole ≤
      2 * α s compactContour - α s compactPole := isMinOn_iff.mp hmin s hs
  linarith

/-- The spin threshold depends on the compact interval and the two size constants. -/
theorem compact_comparison (hS : 22 ≤ S) (C : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ l : ℕ in atTop, ∀ s ∈ Icc 22 S, ∀ ε : ℝ, ∀ z : ℂ,
      ‖z‖ ≤ C * ε ^ 2 * exp (-(l : ℝ) * α s compactContour) →
      D * ε ^ 4 * exp (-(l : ℝ) * α s compactPole) ≤ z.im →
      ‖z‖ ^ 2 ≤ z.im / 4 := by
  obtain ⟨η, hη, hgap⟩ := compact_α_gap hS
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-η)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))).const_mul (4 * C ^ 2)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hD)] with l hl s hs ε z hu hd
  have hl' : 4 * C ^ 2 * exp ((l : ℝ) * -η) ≤ D := by
    rw [Real.exp_natCast_mul]
    exact hl.le
  have hE : exp (-(l : ℝ) * α s compactContour) ^ 2 ≤
      exp ((l : ℝ) * -η) * exp (-(l : ℝ) * α s compactPole) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hgap s hs) (Nat.cast_nonneg (α := ℝ) l)]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
  calc
    _ ≤ 4 * (C * ε ^ 2 * exp (-(l : ℝ) * α s compactContour)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by norm_num)
    _ = (4 * C ^ 2 * ε ^ 4) * exp (-(l : ℝ) * α s compactContour) ^ 2 := by ring
    _ ≤ (4 * C ^ 2 * ε ^ 4) * (exp ((l : ℝ) * -η) * exp (-(l : ℝ) * α s compactPole)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 4 * C ^ 2 * exp ((l : ℝ) * -η) * ε ^ 4 * exp (-(l : ℝ) * α s compactPole) := by ring
    _ ≤ D * ε ^ 4 * exp (-(l : ℝ) * α s compactPole) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl' (by positivity)) (exp_pos _).le
    _ ≤ _ := hd

/-- The actual bank inherits an explicit, spin-independent prefactor, including
the strip length, the kinematic lower bound and the row normalization. -/
theorem partialWave_im_compact {l : ℕ} {θ m ε : ℝ} {σ : ℝ → ℝ}
    {A : Point → ℂ} {B : Bank → Point → ℂ}
    (hs : s ∈ Icc 22 S) (hl : Even l) (hm : 0 ≤ m) (hn : n + 1 ≤ N)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hσ : ContinuousOn σ (Icc 4 18))
    (hnn : ∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x)
    (hf : ∀ x ∈ Icc (15 : ℝ) (31 / 2), m * ε ^ 4 ≤ σ x)
    (hb : HasBankValues A B)
    (hr : ∀ t ∈ Icc (4 - s) 0,
      (upperTrace B s t).im = row σ n θ t + row σ n θ (4 - s - t)) :
    m * compactConstant S N / (4 * π) * ε ^ 4 * exp (-(l : ℝ) * α s compactPole) ≤
      (partialWave B l s).im := by
  have hs' : 4 < s := by linarith [hs.1]
  have hp : 1 / 2 ≤ √((s-4) / s) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by linarith [hs.1] : 0 < s)]
    linarith [hs.1]
  have hh := compact_row hs hn hθ hσ hnn hf l
  have hL := compactConstant_pos (hs.1.trans hs.2) N
  rw [partialWave_im_row hs' hl hb hσ hr]
  calc
    _ = 1 / 2 * (m * ε ^ 4 * (compactConstant S N * exp (-(l : ℝ) * α s compactPole)) /
        (2 * π)) := by ring
    _ ≤ _ := mul_le_mul hp hh (by positivity) (sqrt_nonneg _)

/-- Every prescribed finite upper endpoint and degree cap admits a single spin
threshold, uniform over the coupling and every density meeting the strip bound. -/
theorem compact_quarter (hS : 22 ≤ S) (N : ℕ) (C : ℝ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ l : ℕ in atTop, Even l → ∀ s ∈ Icc 22 S, ∀ ε : ℝ, ∀ n : ℕ, n + 1 ≤ N →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc 4 18) →
      (∀ x ∈ Icc (4 : ℝ) 18, 0 ≤ σ x) →
      (∀ x ∈ Icc (15 : ℝ) (31 / 2), m * ε ^ 4 ≤ σ x) →
      ∀ (A : Point → ℂ) (B : Bank → Point → ℂ), HasBankValues A B →
      (∀ t ∈ Icc (4 - s) 0, (upperTrace B s t).im = row σ n θ t + row σ n θ (4 - s - t)) →
      ‖partialWave B l s‖ ≤ C * ε ^ 2 * exp (-(l : ℝ) * α s compactContour) →
      ‖partialWave B l s‖ ^ 2 ≤ (partialWave B l s).im / 4 := by
  have hL := compactConstant_pos hS N
  have hD : 0 < m * compactConstant S N / (4 * π) := by positivity
  filter_upwards [compact_comparison hS C hD] with l hcomp hl s hs ε n hn θ hθ σ hσ hnn hf A B hb hr hu
  exact hcomp s hs ε _ hu (partialWave_im_compact hs hl hm.le hn hθ hσ hnn hf hb hr)

end Froissart.Rate
