module

public import Froissart.ScalarHolder
public import Froissart.Projection
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separate Hölder exponents on the full half-strip

The state is 1/8-Hölder in transfer and 1/4-Hölder in log energy. The input
to the bilinear map needs only 1/8 in both. Interpolation gives differences
of states in the transfer exponent 1/16 at cost O(|Δ log y|^(1/8)).
Thus the Cauchy estimate can be applied to row differences without losing the
transfer exponent on the individual rows.
-/

@[expose] public section

noncomputable section

open Real Set Metric PaperLib
open scoped Topology

namespace Froissart.Profile

def eighth : HolderExponent := ⟨1/8, by constructor <;> norm_num⟩
def fourth : HolderExponent := ⟨1/4, by constructor <;> norm_num⟩
def sixteenth : HolderExponent := ⟨1/16, by constructor <;> norm_num⟩

abbrev X := Scalar.Band (35/2)
abbrev Time := Ici (0:ℝ)
abbrev Parameters (ν : HolderExponent) := HolderDomain eighth X × HolderDomain ν Time
abbrev Field (ν : HolderExponent) (E : Type*) [SeminormedAddCommGroup E] :=
  LipschitzSum (Parameters ν) E
abbrev State := Field fourth ℝ
abbrev Input := Field eighth ℂ

theorem state_complete : CompleteSpace State := inferInstance

theorem input_complete : CompleteSpace Input := inferInstance

variable {ν : HolderExponent} {E : Type*} [NormedAddCommGroup E]

def pair (ν : HolderExponent) (x : X) (z : Time) : Parameters ν :=
  (Snowflaking.toSnowflaking x,Snowflaking.toSnowflaking z)

def read (f : Field ν E) (x : X) (z : Time) : E := f (pair ν x z)

theorem dist_pair (ν : HolderExponent) (x x' : X) (z z' : Time) :
    dist (pair ν x z) (pair ν x' z') =
      max (dist x x' ^ eighth.val) (dist z z' ^ ν.val) := rfl

theorem point (f : Field ν E) (x : X) (z : Time) : ‖read f x z‖ ≤ ‖f‖ :=
  f.norm_apply_le_norm _

theorem evaluation (x : X) (z : Time) : Continuous (fun f : Field ν E => read f x z) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact point (f-g) x z

theorem space (f : Field ν E) (x x' : X) (z : Time) :
    dist (read f x z) (read f x' z) ≤ ‖f‖ * dist x x' ^ (1/8:ℝ) := by
  have h := f.dist_apply_le_norm_mul_dist (pair ν x z) (pair ν x' z)
  rw [dist_pair, dist_self, Real.zero_rpow ν.property.1.ne',
    max_eq_left (Real.rpow_nonneg dist_nonneg _)] at h
  exact h

theorem time (f : Field ν E) (x : X) (z z' : Time) :
    dist (read f x z) (read f x z') ≤ ‖f‖ * dist z z' ^ ν.val := by
  have h := f.dist_apply_le_norm_mul_dist (pair ν x z) (pair ν x z')
  rw [dist_pair, dist_self, Real.zero_rpow eighth.property.1.ne',
    max_eq_right (Real.rpow_nonneg dist_nonneg _)] at h
  exact h

/-- A direct constructor in terms of two ordinary one-variable seminorms. -/
structure Bounds (ν : HolderExponent) (f : X → Time → E) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  size : ∀ x z, ‖f x z‖ ≤ M
  xmod : ∀ x x' z, dist (f x z) (f x' z) ≤ M * dist x x' ^ (1/8:ℝ)
  zmod : ∀ x z z', dist (f x z) (f x z') ≤ M * dist z z' ^ ν.val

variable {f : X → Time → E} {M : ℝ}

theorem Bounds.joint (h : Bounds ν f M) (u v : Parameters ν) :
    dist (f u.1.val u.2.val) (f v.1.val v.2.val) ≤ 2 * M * dist u v := by
  let x := u.1.val
  let x' := v.1.val
  let z := u.2.val
  let z' := v.2.val
  change dist (f x z) (f x' z') ≤ 2 * M * dist (pair ν x z) (pair ν x' z')
  rw [dist_pair,two_mul,add_mul]
  exact (dist_triangle _ (f x' z) _).trans (add_le_add
    ((h.xmod x x' z).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h.nonneg))
    ((h.zmod x' z z').trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h.nonneg)))

def Bounds.pack (h : Bounds ν f M) : Field ν E where
  toFun u := f u.1.val u.2.val
  isLipschitz' := Metric.isLipschitz_iff_exists_real.mpr ⟨2*M,by linarith [h.nonneg],h.joint⟩
  bddAbove' := ⟨M, by rintro _ ⟨u,rfl⟩; exact h.size _ _⟩

@[simp] theorem Bounds.unpack (h : Bounds ν f M) (x : X) (z : Time) :
    read h.pack x z = f x z := rfl

theorem Bounds.norm (h : Bounds ν f M) : ‖h.pack‖ ≤ 3*M := by
  have hm := h.nonneg
  rw [LipschitzSum.norm_def]
  refine (add_le_add ((h.pack.supNorm_le_iff hm).mpr (fun u => h.size _ _))
    ((h.pack.lipConst_le_iff (by positivity : 0 ≤ 2*M)).mpr h.joint)).trans_eq (by ring)

theorem bounds (g : Field ν E) : Bounds ν (read g) ‖g‖ :=
  ⟨norm_nonneg _,point g,space g,time g⟩

theorem read_ext {g h : Field ν E} (he : ∀ x z, read g x z = read h x z) : g = h :=
  LipschitzSum.ext fun u => he u.1.val u.2.val

/-- A planar difference can be estimated using two separate bounds. -/
theorem rectangular (g : State) (x x' : X) (z z' : Time) :
    dist (read g x z - read g x z') (read g x' z - read g x' z') ≤
      2 * ‖g‖ * dist z z' ^ (1/8:ℝ) * dist x x' ^ (1/16:ℝ) := by
  let d := dist (read g x z - read g x z') (read g x' z - read g x' z')
  have hx : d ≤ 2 * ‖g‖ * dist x x' ^ (1/8:ℝ) := by
    rw [two_mul,add_mul]
    have hu := space g x x' z
    have hv := space g x x' z'
    rw [dist_eq_norm] at hu hv
    unfold d
    rw [dist_eq_norm, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hu hv)
  have hz : d ≤ 2 * ‖g‖ * dist z z' ^ (1/4:ℝ) := by
    have hu := time g x z z'
    have hv := time g x' z z'
    rw [dist_eq_norm] at hu hv
    rw [two_mul,add_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add hu hv)
  have hd : 0 ≤ d := dist_nonneg
  have hd₂ := mul_le_mul hz hx hd (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  change d^2 ≤ _
  rw [sq d]
  refine hd₂.trans_eq ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast dist_nonneg,← Real.rpow_mul_natCast dist_nonneg]
  norm_num
  ring

def rowDifference (g : State) (z z' : Time) : BoundedHolder sixteenth X ℝ :=
  BoundedHolder.ofBounds sixteenth (fun x => read g x z - read g x z')
    (C := ‖g‖ * dist z z' ^ (1/4:ℝ)) (K := 2*‖g‖ * dist z z' ^ (1/8:ℝ))
    (by positivity) (fun x => by rw [← dist_eq_norm]; exact time g x z z')
    (fun x x' => rectangular g x x' z z')

theorem rowDifference_bound (g : State) (z z' : Time) (h : dist z z' ≤ 1) :
    ‖rowDifference g z z'‖ ≤ 3 * ‖g‖ * dist z z' ^ (1/8:ℝ) := by
  have hs := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h
    (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1:ℝ)/8 ≤ 1/4)
  unfold rowDifference
  refine (BoundedHolder.norm_ofBounds_le _ _ (by positivity) _ _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs (norm_nonneg g)]

def energy (z : Time) : ℝ := 4 * exp z.val

def variableTime (y : ℝ) : Time := ⟨max 0 (log (y/4)), le_max_left _ _⟩

theorem variableTime_val {y : ℝ} (hy : 4 ≤ y) : (variableTime y).val = log (y/4) :=
  max_eq_right (log_nonneg ((one_le_div (by norm_num : (0:ℝ)<4)).mpr hy))

theorem energy_variableTime {y : ℝ} (hy : 4 ≤ y) : energy (variableTime y) = y := by
  have hy₀ : 0 < y := by linarith
  rw [energy,variableTime_val hy,exp_log (by positivity)]
  ring

theorem energy_ge (z : Time) : 4 ≤ energy z :=
  le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr z.property)

/-- Positivity on the core and the exact moving threshold, including x = 4. -/
def cone : Set State :=
  {g | (∀ (x : X) (z : Time), energy z * (x.val-4) ≤ 16*x.val → read g x z = 0) ∧
       (∀ (x : X) (z : Time), x.val ≤ 17 → 0 ≤ read g x z)}

theorem zero_mem_cone : (0 : State) ∈ cone := ⟨fun _ _ _ => rfl, fun _ _ _ => le_rfl⟩

theorem isClosed_cone : IsClosed cone := by
  unfold cone
  simp only [ofPred_and,ofPred_forall]
  exact IsClosed.inter
    (isClosed_iInter fun x => isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_eq (evaluation x z) continuous_const)
    (isClosed_iInter fun x => isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le continuous_const (evaluation x z))

theorem vanishing {g : State} (hg : g ∈ cone) (x : X) {y : ℝ} (hy : 4 ≤ y)
    (hy' : y ≤ 560/27) : read g x (variableTime y) = 0 := by
  apply hg.1
  rw [energy_variableTime hy]
  have hx := x.property
  change x.val ∈ Icc (4:ℝ) (35/2) at hx
  nlinarith [hx.1,hx.2,mul_le_mul_of_nonneg_right hy' (sub_nonneg.mpr hx.1)]

end Froissart.Profile

namespace Froissart.Profile

/-- The exact half-strip used by the fixed point. Values of the extension
below energy four play no role. -/
def ofTransfer (q : State) (y x : ℝ) : ℝ :=
  read q (projIcc 4 (35/2:ℝ) (by norm_num) x) (variableTime y)

theorem ofTransfer_eq (q : State) (y : ℝ) (x : X) :
    ofTransfer q y x.val = read q x (variableTime y) := by
  rw [ofTransfer, projIcc_of_mem _ x.property]

theorem variableTime_dist {y v : ℝ} (hy : 4 ≤ y) (hv : y ≤ v) :
    dist (variableTime v) (variableTime y) = log (v/y) := by
  have hy₀ : 0 < y := by linarith
  have hv₀ := hy₀.trans_le hv
  rw [Subtype.dist_eq, Real.dist_eq, variableTime_val (hy.trans hv), variableTime_val hy,
    log_div hv₀.ne' (by norm_num), log_div hy₀.ne' (by norm_num), sub_sub_sub_cancel_right,
    ← log_div hv₀.ne' hy₀.ne', abs_of_nonneg (log_nonneg ((one_le_div hy₀).mpr hv))]

theorem ofTransfer_space (q : State) {x u : ℝ} (hx : x ∈ Icc (4:ℝ) (35/2))
    (hu : u ∈ Icc (4:ℝ) (35/2)) (y : ℝ) :
    |ofTransfer q y x - ofTransfer q y u| ≤ ‖q‖ * |x-u| ^ (1/8:ℝ) := by
  have h := space q ⟨x,hx⟩ ⟨u,hu⟩ (variableTime y)
  rw [← ofTransfer_eq,← ofTransfer_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq] at h
  exact h

theorem ofTransfer_time (q : State) {y v : ℝ} (hy : 4 ≤ y) (hv : y ≤ v) (x : ℝ) :
    |ofTransfer q v x - ofTransfer q y x| ≤ ‖q‖ * log (v/y) ^ (1/4:ℝ) := by
  have h := time q (projIcc 4 (35/2:ℝ) (by norm_num) x) (variableTime v) (variableTime y)
  rw [Real.dist_eq,variableTime_dist hy hv] at h
  exact h

theorem ofTransfer_dormant {q : State} (hq : q ∈ cone)
    {y : ℝ} (hy : 4 ≤ y) (hy' : y ≤ 560/27) (x : ℝ) : ofTransfer q y x = 0 :=
  vanishing hq _ hy hy'

theorem ofTransfer_at_edge {q : State} (hq : q ∈ cone) {y x : ℝ}
    (hy : 4 ≤ y) (hx : x ∈ Icc (4:ℝ) (35/2)) (he : y*(x-4) ≤ 16*x) :
    ofTransfer q y x = 0 := by
  rw [ofTransfer,projIcc_of_mem _ hx]
  apply hq.1
  rwa [energy_variableTime hy]

theorem ofTransfer_nonneg {q : State} (hq : q ∈ cone) {x : ℝ}
    (hx : x ∈ Icc (4:ℝ) 17) (y : ℝ) : 0 ≤ ofTransfer q y x := by
  have he : x ∈ Icc (4:ℝ) (35/2) := ⟨hx.1,by linarith [hx.2]⟩
  rw [ofTransfer,projIcc_of_mem _ he]
  exact hq.2 _ _ hx.2

end Froissart.Profile
