/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Adapted from TauCetiProject/TauCeti@e0c9948c9a026d0ec4127fb1b9869c43aac2c83c,
TauCeti/Topology/MetricSpace/Holder.lean. Extracted the Hölder extension lemmas,
reduced imports to Mathlib and moved the declarations under Froissart.Cauchy.
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace Froissart.Cauchy

open Set Filter Topology
open scoped NNReal ENNReal

/-- A Hölder bound stated with `dist` gives `HolderOnWith`, which is phrased with `edist`. This is
the converse of `HolderOnWith.dist_le`. -/
theorem holder_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- A function that agrees on `s` with a function Hölder on `s` is Hölder on `s`, with the same
constant and exponent. -/
theorem holder_congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s) (h : EqOn f g s) :
    HolderOnWith C r g s := fun x hx y hy => by
  rw [← h hx, ← h hy]
  exact hf x hx y hy

/-- A function that is Hölder on `s` and continuous within `s` at the points of `t ⊆ closure s`
is Hölder on `t` with the same constant and exponent: the Hölder inequality passes to the closure
of `s × s` by continuity within that product. -/
theorem holder_of_subset_closure {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {s t : Set X} (h : HolderOnWith C r f s)
    (hts : t ⊆ closure s) (hf : ∀ x ∈ t, ContinuousWithinAt f s x) : HolderOnWith C r f t := by
  intro a ha b hb
  have hab : (a, b) ∈ closure (s ×ˢ s) := by
    rw [closure_prod_eq]
    exact ⟨hts ha, hts hb⟩
  have h1 : ContinuousWithinAt (fun q : X × X => edist (f q.1) (f q.2)) (s ×ˢ s) (a, b) :=
    ((hf a ha).comp continuousWithinAt_fst mapsTo_fst_prod).edist
      ((hf b hb).comp continuousWithinAt_snd mapsTo_snd_prod)
  have h2 : Continuous fun q : X × X => (C : ℝ≥0∞) * edist q.1 q.2 ^ (r : ℝ) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const.comp continuous_edist)
  exact ContinuousWithinAt.closure_le hab h1 h2.continuousWithinAt
    fun q hq => h q.1 hq.1 q.2 hq.2

/-- A function which is Hölder continuous on `s`, with a positive exponent and values in a complete
space, converges along `s` at each point `x` of the closure of `s`, to the value at `x` of its
extension `extendFrom s f`. -/
theorem holder_tendsto_extendFrom {X Y : Type*} [PseudoEMetricSpace X]
    [EMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) {x : X} (hx : x ∈ closure s) :
    Tendsto f (𝓝[s] x) (𝓝 (extendFrom s f x)) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact _root_.tendsto_extendFrom (CompleteSpace.complete
    ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le (hf.uniformContinuousOn hr) inf_le_right))

/-- **Hölder functions extend to the closure.** A function which is Hölder continuous on `s`, with
a positive exponent and values in a complete space, has an extension `extendFrom s f`, the limit
of `f` along `s`, which agrees with `f` on `s` and is Hölder continuous on the closure of `s`, with
the same constant and exponent. -/
theorem holder_extendFrom_closure {X Y : Type*} [PseudoEMetricSpace X]
    [EMetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) :
    EqOn (extendFrom s f) f s ∧ HolderOnWith C r (extendFrom s f) (closure s) := by
  have heq : EqOn (extendFrom s f) f s := extendFrom_extends (hf.continuousOn hr)
  exact ⟨heq, holder_of_subset_closure (holder_congr hf heq.symm) subset_rfl fun x hx ↦
    (holder_tendsto_extendFrom hf hr hx).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (heq hy).symm)⟩

end Froissart.Cauchy
