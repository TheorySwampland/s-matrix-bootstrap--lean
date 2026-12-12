module

public import Froissart.SeedAnalytic
public import Froissart.SeedPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The optical component on the common three-cut domain

Every oriented term uses the same parameter measure. The two logarithms
that are added may be interchanged. The third logarithm is subtracted.
The transfer cut of the trajectory is at 19, beyond the background.
-/

@[expose] public section

noncomputable section

namespace Froissart.SeedOptical

open SeedSheet SeedTrajectory SeedLog Set MeasureTheory Filter
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity
open scoped Topology Real

def damp (s : ℂ) : ℂ := ((a:ℂ) / s^2)^16
def beta (b : Bool) (z : ℂ) : ℂ := damp (S b z)
def kernel (ν : Measure ℝ) (p : Triple) := damp p.1 * SeedTrajectory.integral ν p
def piece (ν : Measure ℝ) (b : Bool) (z H : ℂ) := kernel ν (S b z,z,H)

def H (i j k : Channel) (b : Bank) (p : Point) : ℂ :=
  L (b j) (coordinate j p) + L (b k) (coordinate k p) - L (b i) (coordinate i p)

def term (ν : Measure ℝ) (i j k : Channel) (b : Bank) (p : Point) :=
  piece ν (b i) (coordinate i p) (H i j k b p)

def banks (ν : Measure ℝ) (b : Bank) (p : Point) :=
  term ν .t .s .u b p + term ν .u .s .t b p + term ν .s .t .u b p

def lower : Bank := fun _ => false
def A (ν : Measure ℝ) := banks ν lower

variable {ν : Measure ℝ} {p : Point} {z : ℂ}

theorem beta_eq (b : Bool) (z : ℂ) :
    beta b z = (2 * (a:ℂ) / (a + Background.root 19 b z))^16 := by
  rw [beta,damp,S_sq,arg,div_div_eq_mul_div,mul_comm (a:ℂ)]

theorem beta_upper (s : ℝ) : beta true s = SeedEllipse.beta s := by
  rw [beta_eq,SeedEllipse.beta_eq]
  rfl

theorem beta_real (b : Bool) {t : ℝ} (ht : t ≤ 19) :
    beta b t = ((2 * a / (a + √(19-t)) : ℝ) : ℂ)^16 := by
  rw [beta_eq,Background.root_below ht]
  push_cast
  rfl

theorem beta_zero (b : Bool) : beta b 0 = 1 := by
  have h := (Complex.ofReal_ne_zero.mpr a_pos.ne')
  simpa [a, ← two_mul, div_self, mul_ne_zero, Real.sqrt_ne_zero'] using
    beta_real b (show (0:ℝ) ≤ 19 by norm_num)

theorem beta_bound (b : Bool) (z : ℂ) : ‖beta b z‖ ≤ a^16 := by
  have hs : 1 ≤ ‖S b z‖ := (S_ge b z).trans (Complex.re_le_norm _)
  rw [beta,damp,norm_pow,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg a_pos.le]
  exact pow_le_pow_left₀ (div_nonneg a_pos.le (sq_nonneg _))
    (div_le_self a_pos.le (one_le_pow₀ hs)) _

theorem kernel_diff [IsFiniteMeasure ν] (hν : Supported ν) :
    DifferentiableOn ℂ (kernel ν) regular := by
  intro x hx
  have h : DifferentiableAt ℂ (fun p : Triple => damp p.1) x := by
    have hf : DifferentiableAt ℂ (fun p : Triple => p.1) x := differentiableAt_fst
    simp only [damp,div_eq_mul_inv]
    exact (((hf.pow 2).inv (pow_ne_zero 2 hx)).const_mul (a:ℂ)).pow 16
  exact h.differentiableWithinAt.mul (integral_diff hν x hx)

theorem piece_eq (ν : Measure ℝ) (b : Bool) (z H : ℂ) :
    piece ν b z H = beta b z * SeedTrajectory.integral ν (S b z,z,H) := rfl

theorem piece_off (ν : Measure ℝ) (b : Bool) (H : ℂ) (hz : z.re < 19 ∨ z.im ≠ 0) :
    piece ν b z H = piece ν false z H := by rw [piece,piece,S_off b hz]

theorem piece_star (ν : Measure ℝ) (b : Bool) (z H : ℂ) :
    piece ν (!b) (star z) (star H) = star (piece ν b z H) := by
  have hr : star (a:ℂ) = (a:ℂ) := Complex.conj_ofReal _
  rw [piece_eq,piece_eq,S_star,integral_reflect,star_mul']
  simp only [beta,damp,S_star,star_pow,star_div₀,hr]

theorem off (hp : p ∈ delayedDomain 19) (i : Channel) :
    (coordinate i p).re < 19 ∨ (coordinate i p).im ≠ 0 := by
  by_cases hi : (coordinate i p).im = 0
  · exact .inl (lt_of_not_ge (fun h => hp i ⟨hi,h⟩))
  exact .inr hi

theorem log_off (hp : p ∈ delayedDomain 19) (i : Channel) :
    (coordinate i p).re < 20 ∨ (coordinate i p).im ≠ 0 :=
  (off hp i).imp (fun h => h.trans (by norm_num)) id

theorem term_diff [IsFiniteMeasure ν] (hν : Supported ν) (i j k : Channel) :
    DifferentiableOn ℂ (term ν i j k lower) (delayedDomain 19) := by
  intro p hp
  have hc (l : Channel) := (differentiable_coordinate l) p
  have hl (l : Channel) := (L_diff (log_off hp l)).comp p (hc l)
  have hs := (S_diff (off hp i)).comp p (hc i)
  have hh := ((hl j).add (hl k)).sub (hl i)
  have hd := (kernel_diff hν).differentiableAt (regular_open.mem_nhds
    (regular_mk false (coordinate i p) (H i j k lower p)))
  exact (hd.comp p (hs.prodMk ((hc i).prodMk hh))).differentiableWithinAt

theorem extension [IsFiniteMeasure ν] (hν : Supported ν) :
    DifferentiableOn ℂ (A ν) (delayedDomain 19) :=
  ((term_diff hν .t .s .u).add (term_diff hν .u .s .t)).add (term_diff hν .s .t .u)

theorem term_hermitian (ν : Measure ℝ) (i j k : Channel) (hp : p ∈ delayedDomain 19) :
    term ν i j k lower (star p.1,star p.2) = star (term ν i j k lower p) := by
  have h : (star (coordinate i p)).re < 19 ∨ (star (coordinate i p)).im ≠ 0 :=
    by simpa using off hp i
  simp only [term, H, lower, coordinate_star, L_star_off (log_off hp j),
    L_star_off (log_off hp k), L_star_off (log_off hp i), ← star_add, ← star_sub]
  exact (piece_off ν true _ h).symm.trans (piece_star ν false _ _)

theorem hermitian (ν : Measure ℝ) (hp : p ∈ delayedDomain 19) :
    A ν (star p.1,star p.2) = star (A ν p) := by
  simp only [A,banks,term_hermitian ν _ _ _ hp,star_add]

theorem crossing (ν : Measure ℝ) (p : Point) :
    A ν p = A ν (p.2,p.1) ∧ A ν p = A ν (p.1,coordinate .u p) := by
  simp only [A,banks,term,H,lower,coordinate,sub_sub_cancel,
    show 4-p.2-p.1 = 4-p.1-p.2 by ring]
  constructor <;> ac_rfl

theorem term_limit [IsFiniteMeasure ν] (hν : Supported ν) (i j k : Channel)
    (b : Bank) (p : Point) :
    Tendsto (term ν i j k lower) (𝓝[approachSet b p] p) (𝓝 (term ν i j k b p)) := by
  have hl (l : Channel) := (L_block zero_lt_one).limit l b p
  have hs := S_block.limit i b p
  have hz := ((continuous_coordinate i).tendsto p).mono_left
    (nhdsWithin_le_nhds (s := approachSet b p))
  have hh := ((hl j).add (hl k)).sub (hl i)
  have ht := hs.prodMk_nhds (hz.prodMk_nhds hh)
  exact ((kernel_diff hν).continuousOn.continuousAt (regular_open.mem_nhds
    (regular_mk (b i) (coordinate i p) (H i j k b p)))).tendsto.comp ht

theorem term_holder [IsFiniteMeasure ν] (hν : Supported ν) (i j k m : Channel) (b : Bank) :
    CompactHolder (1/2) (closedFace m b) (term ν i j k b) := by
  have hl (l : Channel) : CompactHolder (1/2) (closedFace m b) (L (b l) ∘ coordinate l) :=
    (L_compactHolder (b l)).comp (by norm_num) (continuous_coordinate l)
      (fun _ hx => hx.2 l) (by norm_num : (0:ℝ) ≤ 2) (dist_coordinate_le l)
  have hs' : CompactHolder (1/2) {z | OnSide (b i) z} (S (b i)) :=
    CompactHolder.of_bound zero_le_one (fun _ hz _ hw => by rw [one_mul]; exact S_holder hz hw)
  have hs : CompactHolder (1/2) (closedFace m b) (S (b i) ∘ coordinate i) :=
    hs'.comp (by norm_num) (continuous_coordinate i)
      (fun _ hx => hx.2 i) (by norm_num : (0:ℝ) ≤ 2) (dist_coordinate_le i)
  have hz : CompactHolder 1 (closedFace m b) (coordinate i) :=
    CompactHolder.of_bound (by norm_num : (0:ℝ) ≤ 2)
      (fun x _ y _ => by rw [Real.rpow_one]; exact dist_coordinate_le i x y)
  have hh := ((hl j).add (hl k)).sub (hl i)
  have ht := hs.prodMk ((hz.mono_exp (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 1)).prodMk hh)
  exact ht.holomorphic (by norm_num) regular_open (kernel_diff hν) (fun _ _ => S_ne _ _)

theorem boundary [IsFiniteMeasure ν] (hν : Supported ν) : HasBankValues (A ν) (banks ν) := by
  refine bank_of_compactHolder (by norm_num : (0:ℝ)<1/2) ?_ ?_
  · intro b p _
    exact ((term_limit hν .t .s .u b p).add (term_limit hν .u .s .t b p)).add
      (term_limit hν .s .t .u b p)
  · intro i b
    exact ((term_holder hν .t .s .u i b).add (term_holder hν .u .s .t i b)).add
      (term_holder hν .s .t .u i b)

end Froissart.SeedOptical
