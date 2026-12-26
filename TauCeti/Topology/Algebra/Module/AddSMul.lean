/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Moving a short time along a direction

In a topological module $`E` over a topological semiring $`R` (more generally, whenever
$`0 \cdot w = 0`, scalar multiplication is continuous and addition is continuous in each argument),
the point $`b + t \cdot w` tends to $`b` as $`t` tends to $`0`, also within any set of times such as
{lean}`Set.Ioi 0`. This is the limit used to approach a point along a ray: a function continuous at
$`c` which takes a constant value at the points $`c + t \cdot d`, $`t > 0`, takes it at $`c` too
({forward}`TauCeti.eq_of_continuousAt_of_add_smul`). Over a linearly ordered semiring with the order
topology, every short enough initial segment $`[0, \sigma] \cdot w` of the ray along $`w` lies in a
given neighbourhood of $`0` ({forward}`TauCeti.eventually_nhdsGT_forall_Icc_smul_mem`).

Rescaling a plane by $`v \mapsto c + \varepsilon \cdot v` and then again at a point $`w_0` of it, by
centres $`w \to w_0`, gives composed centres $`c + \varepsilon \cdot w` with the same limit as
$`c + \varepsilon \cdot w_0`, along convergent scales $`\varepsilon`
({forward}`TauCeti.tendsto_add_smul_of_tendsto_add_smul`).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- Moving from {lean}`b` in the direction {lean}`w` for a short time, taken in any set {lean}`s` of
times, stays close to {lean}`b`. -/
theorem tendsto_add_smul_nhdsWithin_zero {R E : Type*} [Zero R] [TopologicalSpace R]
    [AddZeroClass E] [TopologicalSpace E] [SeparatelyContinuousAdd E] [SMulWithZero R E]
    [ContinuousSMul R E]
    (s : Set R) (b w : E) : Tendsto (fun t : R => b + t • w) (𝓝[s] 0) (𝓝 b) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by
    have h : Tendsto (fun t : R => t • w) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : R))).smul_const w
    simpa [Function.comp_def] using
      ((SeparatelyContinuousAdd.continuous_const_add (a := b)).tendsto 0).comp h

/-- *Limits along a ray.* A function {lean}`g` continuous at {lean}`c` which equals {lean}`a` at the
points near {lean}`c` satisfying {lean}`P` equals {lean}`a` at {lean}`c`, provided the points
$`c + t \cdot d` satisfy {lean}`P` for every $`t > 0`. -/
theorem eq_of_continuousAt_of_add_smul {R E Y : Type*} [Zero R] [Preorder R] [TopologicalSpace R]
    [(𝓝[>] (0 : R)).NeBot] [AddZeroClass E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
    [SMulWithZero R E] [ContinuousSMul R E] [TopologicalSpace Y] [T2Space Y] {g : E → Y}
    {c d : E} {a : Y} {P : E → Prop} (hg : ContinuousAt g c) (hP : ∀ᶠ c' in 𝓝 c, P c' → g c' = a)
    (hd : ∀ t : R, 0 < t → P (c + t • d)) : g c = a := by
  have hγ := tendsto_add_smul_nhdsWithin_zero (Ioi (0 : R)) c d
  refine tendsto_nhds_unique (hg.tendsto.comp hγ) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hγ.eventually hP, self_mem_nhdsWithin] with t ht ht0
  exact (ht (hd t ht0)).symm

/-- For a neighbourhood {lean}`s` of $`0`, every short enough initial segment $`[0, \sigma] \cdot w`
of the ray along {lean}`w` lies in {lean}`s`. -/
theorem eventually_nhdsGT_forall_Icc_smul_mem {R E : Type*} [Semiring R] [LinearOrder R]
    [NoMaxOrder R] [TopologicalSpace R] [OrderTopology R] [AddCommMonoid E] [TopologicalSpace E]
    [Module R E] [ContinuousSMul R E] {s : Set E} (hs : s ∈ 𝓝 (0 : E)) (w : E) :
    ∀ᶠ σ in 𝓝[>] (0 : R), ∀ τ ∈ Icc 0 σ, τ • w ∈ s := by
  have h : Tendsto (fun τ : R ↦ τ • w) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : R))).smul_const w
  obtain ⟨b, hb, hbs⟩ := exists_Ico_subset_of_mem_nhds (h hs) (exists_gt 0)
  filter_upwards [Ioo_mem_nhdsGT hb] with σ hσ τ hτ
  exact hbs ⟨hτ.1, hτ.2.trans_lt hσ.2⟩

/-- *Composed centres.* Along scales $`\varepsilon \to \varepsilon_0`, centres {lean}`c` with
$`c + \varepsilon \cdot w_0 \to z_0` and points $`w \to w_0`, the composed centres
$`c + \varepsilon \cdot w` tend to {lean}`z₀`. These are the centres of a rescaling at the point
{lean}`w₀` of a plane already rescaled by $`v \mapsto c + \varepsilon \cdot v`. -/
theorem tendsto_add_smul_of_tendsto_add_smul {R E ι : Type*} [Ring R] [TopologicalSpace R]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module R E]
    [ContinuousSMul R E] {l : Filter ι} {ε : ι → R} {c w : ι → E} {z₀ w₀ : E} {ε₀ : R}
    (hε : Tendsto ε l (𝓝 ε₀)) (hc : Tendsto (fun n ↦ c n + ε n • w₀) l (𝓝 z₀))
    (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun n ↦ c n + ε n • w n) l (𝓝 z₀) := by
  have h := hc.add (hε.smul (hw.sub_const w₀))
  rw [sub_self, smul_zero, add_zero] at h
  exact h.congr fun n ↦ by rw [smul_sub, add_add_sub_cancel]

/-- A curve {lean}`c` with $`(c s - x) / s \to d` as $`s \to 0^+` tends to {lean}`x`, since
$`c s - x = s \cdot ((c s - x) / s)`. -/
theorem tendsto_of_tendsto_inv_smul_sub {𝕜 V : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜]
    [TopologicalSpace 𝕜] [AddCommGroup V] [TopologicalSpace V] [ContinuousAdd V] [Module 𝕜 V]
    [ContinuousSMul 𝕜 V] {c : 𝕜 → V} {x d : V}
    (hd : Tendsto (fun s ↦ s⁻¹ • (c s - x)) (𝓝[>] 0) (𝓝 d)) : Tendsto c (𝓝[>] 0) (𝓝 x) := by
  have h0 : Tendsto (fun s : 𝕜 ↦ s • (s⁻¹ • (c s - x)) + x) (𝓝[>] 0) (𝓝 ((0 : 𝕜) • d + x)) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul hd).add_const x
  rw [zero_smul, zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [smul_inv_smul₀ hs.ne', sub_add_cancel]

end TauCeti
