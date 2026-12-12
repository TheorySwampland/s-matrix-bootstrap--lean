module

public import Froissart.KernelThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates in the physical coordinates

The input packets are only evaluated at positive rapidities. The cost in
the two-point estimate is taken at the smaller remaining rapidity. Its
order need not coincide with that of the two physical parameters.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Froissart.Kernel

section
variable {A C B D δ p p' q q' R R' : ℝ} {f g : Packet}

theorem cost_mono : Monotone cost := fun _ _ h =>
  pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (max_le_max le_rfl h)) _

theorem ShapeBound.ordered (hc : ShapeBound C)
    (hp : 1 ≤ p) (hp' : p' ∈ Icc (1:ℝ) 2)
    (hq : q ∈ Icc (0:ℝ) (1/2)) (hq' : q' ∈ Icc (0:ℝ) (1/2))
    (hr : R ≤ R') (hf : Bounded f B) (hg : Bounded g B)
    (hD : 0 ≤ D) (hd : ∀ u v : ℝ, 0 < u → 0 < v → |g (u,v) - f (u,v)| ≤ D) :
    cost R * |fold p' q' R' g - fold p q R f| ≤
      216 * C * B * (|p'-p| + |q'-q| + √(R'-R)) + 32*C*D := by
  rcases le_total (R'-R) 1 with h|h
  · exact hc.diff_bound hp hp' hq hq' ⟨sub_nonneg.mpr hr,h⟩ hf hg hD hd
  have h₀ := hf.nonneg
  have hC := hc.pos
  have h₁ : 1 ≤ |p'-p| + |q'-q| + √(R'-R) := by
    exact (le_sqrt_of_sq_le (by linarith)).trans (le_add_of_nonneg_left (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 216*C*B by positivity)
  have h₃ := (mul_le_mul_of_nonneg_right (cost_mono hr) (abs_nonneg _)).trans
    (hc.single hp'.1 hq' hg R').2
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (cost_pos R).le).trans ?_
  rw [mul_add]
  linarith only [h₂,h₃,(hc.single hp hq hf R).2,show 0 ≤ C*B by positivity,
    show 0 ≤ C*D by positivity]

theorem ShapeBound.both (hc : ShapeBound C)
    (hp : p ∈ Icc (1:ℝ) 2) (hp' : p' ∈ Icc (1:ℝ) 2)
    (hq : q ∈ Icc (0:ℝ) (1/2)) (hq' : q' ∈ Icc (0:ℝ) (1/2))
    (hf : Bounded f B) (hg : Bounded g B)
    (hD : 0 ≤ D) (hd : ∀ u v : ℝ, 0 < u → 0 < v → |f (u,v) - g (u,v)| ≤ D)
    (R R' : ℝ) :
    cost (min R R') * |fold p q R f - fold p' q' R' g| ≤
      216 * C * B * (|p-p'| + |q-q'| + √|R-R'|) + 32*C*D := by
  rcases le_total R' R with h|h
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hc.ordered hp'.1 hp hq' hq h hg hf hD hd
  rw [min_eq_left h,abs_sub_comm,abs_sub_comm p p',abs_sub_comm q q',abs_sub_comm R R',
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact hc.ordered hp.1 hp' hq hq' h hf hg hD
    (fun u v hu hv => by rw [abs_sub_comm]; exact hd u v hu hv)

end

variable {A B C δ : ℝ}

/-- Data at a physical observation point with positive first coordinate above threshold. -/
structure Site (A B : ℝ) where
  z : ℝ
  l : ℝ
  p : ℝ
  off : ℝ
  a : ℝ
  f : Packet
  z_nonneg : 0 ≤ z
  l_nonneg : 0 ≤ l
  q_mem : exp (-l) ∈ Icc (0:ℝ) (1/2)
  power : p ∈ Icc (1:ℝ) 2
  offset : |off| ≤ A
  size : |a| ≤ A
  packet : Bounded f B

namespace Site

variable (s t : Site A B)

def q := exp (-s.l)
def left := s.z + s.off - s.l
def val := fold s.p s.q s.left s.f
def pref := cost s.z * damp s.p s.l
def result := s.a * s.pref * s.val

theorem q_pos : 0 < s.q := exp_pos _
theorem q_le : s.q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr s.l_nonneg)
theorem pref_pos : 0 < s.pref := mul_pos (cost_pos _) (damp_pos _ _)
theorem slide : s.z ≤ s.left+s.l+A := by unfold left; linarith [(abs_le.mp s.offset).1]

theorem pref_le (ha : 0 ≤ A) : s.pref ≤ allowance A * s.q * cost s.left :=
  damp_cost s.power.1 ha s.l_nonneg (by linarith [s.slide])

theorem val_le (hc : ShapeBound C) : cost s.left * |s.val| ≤ 32*C*B :=
  (hc.single s.power.1 s.q_mem s.packet _).2

theorem basic (ha : 0 ≤ A) (hc : ShapeBound C) :
    s.pref * |s.val| ≤ allowance A * s.q * (32*C*B) := by
  refine (mul_le_mul_of_nonneg_right (s.pref_le ha) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.val_le hc) (mul_nonneg (allowance_pos ha).le s.q_pos.le)

theorem result_le (ha : 0 ≤ A) (hc : ShapeBound C) :
    |s.result| ≤ A * (allowance A * s.q * (32*C*B)) := by
  rw [result,abs_mul,abs_mul,abs_of_pos s.pref_pos,mul_assoc]
  exact mul_le_mul s.size (s.basic ha hc) (mul_nonneg s.pref_pos.le (abs_nonneg _)) ha

/-- All increments are controlled by the same small number. The packet
has weaker regularity than the smooth parameters. -/
structure Near (s t : Site A B) (δ : ℝ) : Prop where
  small : δ ∈ Icc (0:ℝ) 1
  energy : |s.z-t.z| ≤ δ^2
  params : |s.p-t.p|+|s.q-t.q| ≤ A*δ^2
  shift : |s.off-t.off| ≤ A*δ^2
  coeff : |s.a-t.a| ≤ A*δ^2
  input : ∀ u v : ℝ, 0 < u → 0 < v → |s.f (u,v)-t.f (u,v)| ≤ B*δ

variable {s t}

theorem Near.symm (h : Near s t δ) : Near t s δ where
  small := h.small
  energy := by rw [abs_sub_comm]; exact h.energy
  params := by rw [abs_sub_comm,abs_sub_comm t.q]; exact h.params
  shift := by rw [abs_sub_comm]; exact h.shift
  coeff := by rw [abs_sub_comm]; exact h.coeff
  input u v hu hv := by rw [abs_sub_comm]; exact h.input _ _ hu hv

theorem Near.dz (h : Near s t δ) : |s.z-t.z| ≤ δ :=
  h.energy.trans (by nlinarith [h.small.1,h.small.2])

theorem Near.cost (h : Near s t δ) : |Kernel.cost s.z - Kernel.cost t.z| ≤
    3 * δ * Kernel.cost s.z := by
  have h₀ := s.z_nonneg
  have h₁ := t.z_nonneg
  have h₂ := h.small.1
  have ht : t.z ≤ s.z+1 := by linarith [(abs_le.mp h.dz).1,h.small.2]
  rw [Kernel.cost,Kernel.cost, max_eq_right h₀,max_eq_right h₁,sq_sub_sq,
    abs_mul,add_sub_add_left_eq_sub,abs_of_nonneg (by positivity : 0 ≤ 1+s.z+(1+t.z))]
  have hu : 1+s.z+(1+t.z) ≤ 3*(1+s.z)^2 := by nlinarith
  exact (mul_le_mul hu h.dz (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Near.translate (h : Near s t δ) (ha : 1 ≤ A) (hl : t.l ≤ s.l) :
    s.q * √|s.left-t.left| ≤ (1+2*A)*δ := by
  have hδ := h.small.1
  have ha₀ : 0 ≤ A := by linarith
  have hb : |s.q-t.q| ≤ A*δ^2 := by linarith [h.params,abs_nonneg (s.p-t.p)]
  have hgap := damp_sqrt t.l_nonneg hl
  change s.q * √|s.l-t.l| ≤ √|s.q-t.q| at hgap
  have hs := pow_le_pow_left₀ (mul_nonneg s.q_pos.le (sqrt_nonneg _)) hgap 2
  rw [mul_pow,sq_sqrt (abs_nonneg _),sq_sqrt (abs_nonneg _)] at hs
  have hsq : s.q ^ 2 ≤ 1 := by nlinarith [s.q_pos,s.q_le]
  have hv : |s.left-t.left| ≤ (1+A)*δ^2+|s.l-t.l| := by
    rw [left,left,sub_sub_sub_comm,add_sub_add_comm]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      ((add_le_add h.energy h.shift).trans_eq (by ring))) le_rfl)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (abs_nonneg _),mul_pow]
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
  have hu := mul_le_of_le_one_left (show 0 ≤ (1+A)*δ^2 by positivity) hsq
  have hw := mul_le_mul_of_nonneg_right (show 1+2*A ≤ (1+2*A)^2 by nlinarith)
    (sq_nonneg δ)
  linarith only [hu,hs,hb,hw]

theorem Near.pref_min (h : Near s t δ) (ha : 0 ≤ A) (hl : t.l ≤ s.l) :
    s.pref ≤ allowance A * s.q * Kernel.cost (min s.left t.left) := by
  apply damp_cost s.power.1 ha s.l_nonneg
  rcases le_total s.left t.left with hr|hr
  · rw [min_eq_left hr]
    linarith [s.slide]
  rw [min_eq_right hr]
  linarith [t.slide,(abs_le.mp h.dz).2,h.small.2]

end Site
end Froissart.Kernel
