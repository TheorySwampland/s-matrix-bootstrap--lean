module

public import Froissart.BoundaryAlgebra
public import Froissart.EllipseBound
public import Froissart.EllipseKernel
public import Froissart.HeineReal
public import Froissart.Odd
public import Froissart.Orthogonal
public import Froissart.RateFixed
public import Froissart.Resolvent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

section

/-! # One analytic amplitude, its waves and its optical theorem -/

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open Real Set Filter MeasureTheory
open scoped Topology

namespace Froissart

/-- The analytic data, before nonlinear constraints. -/
structure Amplitude (p : ℝ) (A : Point → ℂ) (B : Bank → Point → ℂ) : Prop
    extends AnalyticBlock p A B where
  crossing : ∀ q ∈ domain, A q = A (q.2, q.1) ∧ A q = A (q.1, coordinate .u q)

variable {A A' : Point → ℂ} {B B' : Bank → Point → ℂ} {p : ℝ}
  {n : ℕ} {s : ℝ}

theorem Amplitude.add (h : Amplitude p A B) (h' : Amplitude p A' B') :
    Amplitude p (A + A') (B + B') := by
  refine ⟨h.toAnalyticBlock.add h'.toAnalyticBlock, fun q hq => ?_⟩
  exact ⟨congrArg₂ (· + ·) (h.crossing q hq).1 (h'.crossing q hq).1,
    congrArg₂ (· + ·) (h.crossing q hq).2 (h'.crossing q hq).2⟩

theorem Amplitude.smul (h : Amplitude p A B) (r : ℝ) : Amplitude p (r • A) (r • B) :=
  ⟨h.toAnalyticBlock.smul r, fun q hq =>
    ⟨congrArg (r • ·) (h.crossing q hq).1, congrArg (r • ·) (h.crossing q hq).2⟩⟩

theorem Amplitude.odd_wave (h : Amplitude p A B) (hn : Odd n) (hs : 4 ≤ s) :
    partialWave B n s = 0 :=
  partialWave_odd h.boundary (fun q hq => (h.crossing q hq).2) hn hs

theorem partialWave_add (h : HasBankValues A B) (h' : HasBankValues A' B')
    (n : ℕ) (hs : 4 ≤ s) :
    partialWave (B + B') n s = partialWave B n s + partialWave B' n s := by
  have he : upperTrace (B + B') s = fun t => upperTrace B s t + upperTrace B' s t := rfl
  simp only [partialWave, he, add_mul, intervalIntegral.integral_add
    (partialWave_intervalIntegrable h n hs) (partialWave_intervalIntegrable h' n hs), add_div]

theorem partialWave_smul (r : ℝ) (B : Bank → Point → ℂ) (n : ℕ) (s : ℝ) :
    partialWave (r • B) n s = (r : ℂ) * partialWave B n s := by
  have he : upperTrace (r • B) s = fun t => (r : ℂ) * upperTrace B s t := by
    funext t
    exact Complex.real_smul
  simp only [partialWave, he, mul_assoc, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- Taking a linear combination of analytic data cannot independently vary the partial waves. -/
theorem partialWave_scale_add (h : HasBankValues A B) (h' : HasBankValues A' B')
    (r : ℝ) (n : ℕ) (hs : 4 ≤ s) :
    partialWave (r • B + B') n s =
      (r : ℂ) * partialWave B n s + partialWave B' n s := by
  have hr : HasBankValues (r • A) (r • B) := by
    rw [show r • A = fun p => (r : ℂ) * A p by funext; exact Complex.real_smul,
      show r • B = fun b p => (r : ℂ) * B b p by funext; exact Complex.real_smul]
    exact bank_mul (AnalyticBlock.const r).boundary h
  rw [partialWave_add hr h' n hs, partialWave_smul]

/-- The upper half of the disk condition follows from its quadratic half. -/
theorem disk_upper {z : ℂ} (h : ‖z‖^2 ≤ z.im) : z.im ≤ 1 := by
  have h' := h.trans (Complex.im_le_norm z)
  exact (Complex.im_le_norm z).trans (by nlinarith)

/-- Exact low-energy equality and the high-energy disk reduce to even degrees.
Elasticity is allowed beyond the specified threshold. -/
theorem Amplitude.admissible (h : Amplitude p A B) {T : ℝ} (hT : 16 ≤ T)
    (he : ∀ l : ℕ, Even l → ∀ u : ℝ, 4 < u → u ≤ T →
      (partialWave B l u).im = ‖partialWave B l u‖^2)
    (hi : ∀ l : ℕ, Even l → ∀ u : ℝ, T < u →
      ‖partialWave B l u‖^2 ≤ (partialWave B l u).im) :
    Admissible A B := by
  refine ⟨h.holomorphic, h.hermitian, h.crossing, h.toAnalyticBlock.polynomialBound,
    h.boundary, ?_, ?_, partialWave_threshold h.boundary⟩
  · intro l u hu hu'
    rcases Nat.even_or_odd l with hl|hl
    · exact he l hl u hu (hu'.trans hT)
    · simp [h.odd_wave hl hu.le]
  · intro l u hu
    have hu' : 4 < u := by linarith
    suffices hle : ‖partialWave B l u‖^2 ≤ (partialWave B l u).im from ⟨hle, disk_upper hle⟩
    rcases Nat.even_or_odd l with hl|hl
    · rcases le_or_gt u T with h₁|h₁
      · exact (he l hl u hu' h₁).ge
      · exact hi l hl u h₁
    · simp [h.odd_wave hl hu'.le]

/-- Quantitative slack for a sum. Absorption is allowed to vanish. -/
theorem disk_add {z w : ℂ} (hz : ‖z‖^2 ≤ z.im / 4) (hw : ‖w‖^2 ≤ w.im / 4) :
    ‖z+w‖^2 ≤ (z+w).im := by
  rw [Complex.add_im]
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

theorem disk_scale {z : ℂ} {K ε : ℝ} (he : 0 ≤ ε) (hk : ε*K ≤ 1/4)
    (hi : 0 ≤ z.im) (hz : ‖z‖^2 ≤ K*z.im) :
    ‖(ε : ℂ)*z‖^2 ≤ ((ε : ℂ)*z).im/4 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he, mul_pow, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
  calc
    _ ≤ ε^2*(K*z.im) := by gcongr
    _ = (ε*K)*(ε*z.im) := by ring
    _ ≤ 1/4*(ε*z.im) := mul_le_mul_of_nonneg_right hk (mul_nonneg he hi)
    _ = _ := by ring

/-- A positive ordinary limit supplies one threshold for the complete real tail. -/
theorem tail_of_limit (B : Bank → Point → ℂ) {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun s => crossSection B s / (log s)^2) atTop (𝓝 c)) :
    ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
      ∀ s ≥ s₀, cLower ≤ crossSection B s / (log s)^2 ∧
        crossSection B s / (log s)^2 ≤ cUpper := by
  obtain ⟨s₀, h⟩ := eventually_atTop.1
    ((eventually_gt_atTop (16:ℝ)).and
      (hlim.eventually (Ioo_mem_nhds (show c / 2 < c by linarith) (show c < 3*c/2 by linarith))))
  exact ⟨c/2, 3*c/2, s₀, half_pos hc, by linarith, (h s₀ le_rfl).1,
    fun s hs => ⟨(h s hs).2.1.le, (h s hs).2.2.le⟩⟩

end Froissart

end

section

/-!
# A lower bound uniform in energy and spin

The angular argument is allowed to approach one. Integrate Heine's formula on
a short, *fixed* rapidity interval, paying a slightly larger transfer b' instead
of a spin-dependent prefactor. The pair b = 4.1 and b' = 4.15 leaves room for
the squared contour with endpoint 1.05.
-/

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open Real MeasureTheory Set Filter

namespace Froissart

/-- Monotone in the degree outside the focal segment on the right. -/
theorem legendre_step {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ legendre n x ∧ legendre n x ≤ legendre (n+1) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h : 1 ≤ legendre (n+1) x := ih.1.trans ih.2
    refine ⟨h, ?_⟩
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+2 by positivity)
    rw [legendre_recurrence n x]
    have he := mul_le_mul_of_nonneg_left ih.2 (show (0:ℝ) ≤ n+1 by positivity)
    have hg := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2*n+3 by positivity)
      (sub_nonneg.mpr hx)) (zero_le_one.trans h)
    linarith only [he, hg]

/-- A general comparison under an increase of the rapidity scale. -/
theorem qLeg_lower {x y c : ℝ} (hx : 1 < x) (hxy : x ≤ y) (hc : 1 < c)
    (hr : radial x * c ≤ radial y) (n : ℕ) :
    arcosh c * exp (-((n : ℝ) + 1) * arcosh y) ≤ qLeg n x := by
  have ht := arcosh_pos hc
  have hI := integrableOn_heinePower n hx
  have ha : ∀ u ∈ Ioo 0 (arcosh c),
      exp (-((n : ℝ) + 1) * arcosh y) ≤ heinePower n x u := by
    intro u hu
    have hcosh := cosh_strictMonoOn.monotoneOn (mem_Ici.mpr hu.1.le)
      (mem_Ici.mpr ht.le) hu.2.le
    rw [cosh_arcosh hc.le] at hcosh
    have hb : heineBase x u ≤ exp (arcosh y) := by
      rw [exp_arcosh (hx.le.trans hxy)]
      exact add_le_add hxy ((mul_le_mul_of_nonneg_left hcosh (radial_pos hx).le).trans hr)
    rw [neg_mul, exp_neg, ← Nat.cast_succ, exp_natCast_mul, heinePower]
    exact inv_anti₀ (pow_pos (heineBase_pos hx u) _)
        (pow_le_pow_left₀ (heineBase_pos hx u).le hb (n+1))
  have h₀ := setIntegral_ge_of_const_le measurableSet_Ioo
    (measure_Ioo_lt_top (μ := volume) (a := (0:ℝ)) (b := arcosh c)).ne ha
    (hI.mono_set Ioo_subset_Ioi_self)
  rw [Real.volume_real_Ioo_of_le ht.le, sub_zero, smul_eq_mul] at h₀
  refine h₀.trans (setIntegral_mono_set hI ?_ ?_)
  · exact ae_of_all _ fun u => (heinePower_pos n hx u).le
  · exact ae_of_all _ fun _ hu => hu.1

/-- For any displacement from threshold, one fixed amount of rapidity suffices. -/
theorem scaled_qLeg_lower {d b b' c : ℝ} (hd : 0 < d) (hb : 0 < b) (hc : 1 < c)
    (hbb : c^2 * b ≤ b') (n : ℕ) :
    arcosh c * exp (-((n:ℝ)+1) * arcosh (1+2*b'/d)) ≤ qLeg n (1+2*b/d) := by
  have hc₀ := zero_lt_one.trans hc
  have hb' : b ≤ b' :=
    (le_mul_of_one_le_left hb.le (one_le_pow₀ hc.le)).trans hbb
  have hx : 1 < 1 + 2*b/d := lt_add_of_pos_right _ (by positivity)
  have hxy : 1 + 2*b/d ≤ 1 + 2*b'/d := by gcongr
  apply qLeg_lower hx hxy hc _ n
  apply le_of_sq_le_sq _ (radial_pos (hx.trans_le hxy)).le
  rw [mul_pow, radial_sq hx, radial_sq (hx.trans_le hxy)]
  have h₁ := mul_le_mul hbb (add_le_add_left hb' d) (by positivity) (hb.trans_le hb').le
  field_simp
  linarith only [h₁]

/-- A numerical choice valid on the full physical half-line. -/
theorem qLeg_light_lower {s : ℝ} (hs : 4 < s) (n : ℕ) :
    arcosh (201/200) * exp (-((n:ℝ)+1) * Rate.α s Rate.b') ≤
      qLeg n (1 + 2*Rate.b/(s-4)) :=
  scaled_qLeg_lower (sub_pos.mpr hs) (by norm_num [Rate.b]) (by norm_num)
    (by norm_num [Rate.b, Rate.b']) n

open Polynomial

/-- Multiplication by the smaller degree polynomial can be pulled out through
the Neumann kernel, evaluated at the pole. -/
theorem resolvent_pair_le {x : ℝ} (hx : 1 < x) {k l : ℕ} (hkl : k ≤ l) :
    (1 / 2 * ∫ t in (-1 : ℝ)..1, legendre k t * legendre l t / (x - t)) =
      legendre k x * qLeg l x := by
  let p : ℂ[X] := ((shiftedLegendre k).map (Int.castRingHom ℂ)).comp
    (C (2:ℂ)⁻¹ * (1-X))
  have he (a : ℝ) : p.eval (a:ℂ) = (legendre k a : ℂ) := by
    rw [legendre_coe]
    simp [p, div_eq_inv_mul]
  have hd : p.degree ≤ (l : WithBot ℕ) := by
    refine degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
    dsimp only [p]
    rw [natDegree_comp]
    have hd₁ : (C (2:ℂ)⁻¹ * (1-X)).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le 1 X).trans (by simp))
    exact (Nat.mul_le_mul (natDegree_map_le.trans (natDegree_shiftedLegendre k).le) hd₁).trans
      (by simpa using hkl)
  have ho : (∫ t in (-1 : ℝ)..1,
      (p /ₘ (X - C (x:ℂ))).eval (t:ℂ) * (legendre l t : ℂ)) = 0 := by
    by_cases hp₀ : p = 0
    · simp [hp₀]
    exact integral_mul_legendre_zero_complex _ ((degree_divByMonic_lt p _ hp₀
      (by rw [degree_X_sub_C]; norm_num)).trans_le hd)
  have ha := neumannQ_mul_poly_of_orthogonal (n := l) (offSegment_of_gt hx) p ho
  rw [neumannQ_ofReal l hx] at ha
  simp_rw [he] at ha
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat] using ha.symm

/-- Closed form for the single pole against a product of arbitrary spins. -/
theorem resolvent_pair {x : ℝ} (hx : 1 < x) (k l : ℕ) :
    (1 / 2 * ∫ t in (-1 : ℝ)..1, legendre k t * legendre l t / (x - t)) =
      legendre (min k l) x * qLeg (max l k) x := by
  rcases le_total k l with h | h
  · rw [min_eq_left h, max_eq_left h]
    exact resolvent_pair_le hx h
  · rw [min_eq_right h, max_eq_right h, ← resolvent_pair_le hx h]
    simp_rw [mul_comm (legendre k _) (legendre l _)]

/-- Uniform one-pole floor for the positive polynomial approximation to the filter. -/
theorem light_resolvent_lower {s : ℝ} (hs : 4 < s) (l k : ℕ) :
    arcosh (201/200) * exp (-(((max l k : ℕ):ℝ)+1) * Rate.α s Rate.b') ≤
      1 / 2 * ∫ t in (-1 : ℝ)..1,
        legendre k t * legendre l t / (1 + 2*Rate.b/(s-4) - t) := by
  have hx : 1 < 1 + 2*Rate.b/(s-4) :=
    lt_add_of_pos_right _ (div_pos (by norm_num [Rate.b]) (sub_pos.mpr hs))
  rw [resolvent_pair hx]
  exact (qLeg_light_lower hs (max l k)).trans
    (le_mul_of_one_le_left (qLeg_pos _ hx).le (legendre_step hx.le _).1)

end Froissart

end

section

/-!
# The forward limit needs no independent estimate for the correction

The same integrated contour bound that controls all spins also bounds the forward
value by Cauchy's formula. This is used before selecting the final coupling.
-/

open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open Set Real Filter MeasureTheory
open scoped Topology

namespace Froissart

variable {A : Point → ℂ} {B : Bank → Point → ℂ}

theorem upperTrace_zero_le_contourMass (h : HasBankValues A B)
    (ha : DifferentiableOn ℂ A domain) {s r : ℝ} (hs : 4 < s) (hr : 1 < r)
    (hmin : 1 ≤ ellipseVertex s r) (hmax : ellipseVertex s r < 4) :
    ‖upperTrace B s 0‖ ≤ contourMass B s r := by
  have hr₀ := zero_lt_one.trans hr
  have hclear (t : ℝ) : 1 ≤ (s-4)/2 * ‖ellipsePath r t - 1‖ := by
    have he := ellipse_clearance (ellipsePath r t)
      (show (1:ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    rw [Complex.ofReal_one, ellipseRadius_ellipsePath hr₀] at he
    refine hmin.trans ?_
    unfold ellipseVertex
    linarith only [mul_le_mul_of_nonneg_left he (sub_pos.mpr hs).le]
  have hf := analyticOnNhd_bankSlice_ellipse h ha (fun _ => true) hs.le hmax
  have hc := cauchy_integral_ellipse hr hf (z := 1) (by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp,
      ellipseRadius_ofReal (by norm_num : (1:ℝ) ∈ Icc (-1 : ℝ) 1)]
    exact ellipse_sum_gt_two hr)
  have hi : ‖2 * (π:ℂ) * Complex.I *
      (bankSlice B (fun _ => true) s ∘ transferOfCos s) 1‖ ≤ contourMass B s r := by
    rw [← hc, contourMass]
    apply intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
    · refine .of_forall fun t _ => ?_
      have hpos : 0 < ‖ellipsePath r t - 1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (by
          simpa using ellipsePath_ne_ofReal hr
            (show (1:ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) t))
      rw [Function.comp_apply, norm_mul, norm_div, deriv_ellipseTransfer,
        norm_mul, norm_div, Complex.norm_ofNat, show (s:ℂ) - 4 = ((s - 4 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs).le]
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      unfold ellipseTransfer
      have hu := mul_le_mul_of_nonneg_left (hclear t)
        (mul_nonneg (norm_nonneg (deriv (ellipsePath r) t))
          (norm_nonneg (bankSlice B (fun _ => true) s (transferOfCos s (ellipsePath r t)))))
      linarith only [hu]
    · exact ((continuous_bank_ellipse h ha (fun _ => true) hs.le hr hmax).norm.mul
        (continuous_deriv_ellipseTransfer s hr₀).norm).intervalIntegrable _ _
  have h₁ : (bankSlice B (fun _ => true) s ∘ transferOfCos s) 1 = upperTrace B s 0 := by
    simp [Function.comp, bankSlice, transferOfCos, upperTrace]
  rw [h₁, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    Real.norm_of_nonneg Real.pi_pos.le, mul_one] at hi
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])) hi

theorem tail_small_of_mass (h : HasBankValues A B)
    (ha : DifferentiableOn ℂ A domain) {C M p τ : ℝ} (hp : p < 1)
    (hτ : 1 ≤ τ) (hcut : τ < 4)
    (hm : ∀ᶠ s : ℝ in atTop, contourMass B s (ellipseScale s τ) ≤ C * log s ^ M * s ^ p) :
    ∀ᶠ s : ℝ in atTop, ‖upperTrace B s 0‖ ≤ s := by
  have ho := (isLittleO_log_rpow_rpow_atTop M (sub_pos.mpr hp)).const_mul_left C
  filter_upwards [eventually_gt_atTop (4:ℝ), hm, ho.bound zero_lt_one] with s hs hM' h₀
  have hs₀ : 0 < s := by linarith
  have ht := zero_lt_one.trans_le hτ
  have hr := one_lt_ellipseScale hs ht
  have hv := ellipseVertex_ellipseScale hs ht.le
  have hlog : C * log s ^ M ≤ s ^ (1-p) := by
    change ‖C * log s ^ M‖ ≤ 1 * ‖s ^ (1-p)‖ at h₀
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs₀.le _), Real.norm_eq_abs] at h₀
    exact (le_abs_self _).trans h₀
  refine (upperTrace_zero_le_contourMass h ha hs hr (hv.symm ▸ hτ) (hv.trans_lt hcut)).trans
    (hM'.trans ?_)
  exact (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hs₀.le p)).trans_eq (by
    rw [← Real.rpow_add hs₀, sub_add_cancel, Real.rpow_one])

theorem crossSection_negligible (h : ∀ᶠ s : ℝ in atTop, ‖upperTrace B s 0‖ ≤ s) :
    Tendsto (fun s => crossSection B s / (log s)^2) atTop (𝓝 0) := by
  have hl : Tendsto (fun s : ℝ => (log s)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop
  refine squeeze_zero_norm' ?_ (hl.const_div_atTop (16*π))
  filter_upwards [eventually_ge_atTop (16:ℝ), h] with s hs hu
  have hs₀ : 0 < s := by linarith
  have hd : s/2 ≤ √(s*(s-4)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hd₀ : 0 < √(s*(s-4)) := by linarith
  rw [norm_div, Real.norm_of_nonneg (sq_nonneg (log s))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [crossSection, norm_div, norm_mul, Real.norm_of_nonneg hd₀.le,
    Real.norm_of_nonneg (by positivity : 0 ≤ 8 * π), Real.norm_eq_abs, div_le_iff₀ hd₀]
  have him := (Complex.abs_im_le_norm (upperTrace B s 0)).trans hu
  exact (mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ 8 * π)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hd pi_pos.le])

theorem forward_scale_add (B B' : Bank → Point → ℂ) (ε : ℝ) (s : ℝ) :
    crossSection (ε • B + B') s / (log s)^2 =
      ε * (crossSection B s / (log s)^2) + crossSection B' s / (log s)^2 := by
  have he : upperTrace (ε • B + B') s 0 =
      (ε:ℂ) * upperTrace B s 0 + upperTrace B' s 0 :=
    congrArg (· + upperTrace B' s 0) (Complex.real_smul (x := ε) (z := upperTrace B s 0))
  rw [crossSection, crossSection, crossSection, he, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- One contour estimate controls both the optical theorem and the correction's waves. -/
theorem forward_limit_of_mass {S : Bank → Point → ℂ} (h : HasBankValues A B)
    (ha : DifferentiableOn ℂ A domain) {C M c : ℝ} (ε : ℝ)
    (hl : Tendsto (fun s => crossSection S s / (log s)^2) atTop (𝓝 c))
    (hm : ∀ᶠ s : ℝ in atTop, contourMass B s (ellipseScale s Rate.τ) ≤
      C * log s ^ M * s ^ Rate.p Rate.τ) :
    Tendsto (fun s => crossSection (ε • S + B) s / (log s)^2) atTop (𝓝 (ε*c)) := by
  have hc := tail_small_of_mass h ha (Rate.p_cap Rate.τ_mem).2
    (by norm_num [Rate.τ]) (by norm_num [Rate.τ]) hm
  have ha' := (hl.const_mul ε).add (crossSection_negligible hc)
  rw [add_zero] at ha'
  exact ha'.congr' (Eventually.of_forall fun s => (forward_scale_add S B ε s).symm)

end Froissart

end
