/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Discrete subgroups of topological modules contain no lines

Let $`\mathbb{k}` be a preconnected topological semiring, such as $`\mathbb{R}` or $`\mathbb{C}`,
acting continuously on a topological module $`E`. A discrete additive subgroup of $`E` contains no
$`\mathbb{k}`-line through the origin: if every scalar multiple $`t \cdot v` of a vector $`v` lies
in the subgroup, then $`t \mapsto t \cdot v` is a continuous map from the preconnected space
$`\mathbb{k}` to the discrete subgroup, hence constant, so $`v = 1 \cdot v = 0 \cdot v = 0`.
Consequently two $`\mathbb{k}`-linear maps into $`E` that agree after an additive homomorphism with
discrete kernel are equal.

## Main results

* {forward}`AddSubgroup.eq_zero_of_forall_smul_mem`: a discrete subgroup contains no
  $`\mathbb{k}`-line through the origin.
* {forward}`AddMonoidHom.linearMap_ext_of_discreteTopology_ker`: two $`\mathbb{k}`-linear maps that
  agree after an additive homomorphism with discrete kernel are equal.
-/

public section

namespace AddSubgroup

/-- A discrete additive subgroup of a topological module over a preconnected topological semiring
{lean}`𝕜`, such as a real or complex topological vector space, contains no {lean}`𝕜`-line through
the origin. -/
theorem eq_zero_of_forall_smul_mem {𝕜 E : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [PreconnectedSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    (G : AddSubgroup E) [DiscreteTopology G] {v : E} (hv : ∀ t : 𝕜, t • v ∈ G) : v = 0 := by
  -- The line `t ↦ t • v`, as a continuous map from `𝕜` to the discrete space `G`, is constant.
  have hc : Continuous fun t : 𝕜 ↦ (⟨t • v, hv t⟩ : G) := by fun_prop
  simpa using congrArg Subtype.val (hc.isConst_of_preconnectedSpace 1 0)

end AddSubgroup

/-- Two {lean}`𝕜`-linear maps to a topological {lean}`𝕜`-module {lean}`V`, over a preconnected
topological semiring {lean}`𝕜`, that agree after an additive homomorphism {lean}`e` out of {lean}`V`
with discrete kernel are equal. -/
theorem AddMonoidHom.linearMap_ext_of_discreteTopology_ker {𝕜 V B W : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [PreconnectedSpace 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [ContinuousSMul 𝕜 V] [AddZeroClass B] (e : V →+ B) [DiscreteTopology e.ker]
    [AddCommMonoid W] [Module 𝕜 W] {F G : W →ₗ[𝕜] V} (hFG : ∀ w, e (F w) = e (G w)) : F = G := by
  ext w
  -- The `𝕜`-line through `F w - G w` lies in the discrete kernel, so `F w - G w = 0`.
  refine sub_eq_zero.1 (e.ker.eq_zero_of_forall_smul_mem (𝕜 := 𝕜) fun t ↦ ?_)
  -- A multiple of `F w - G w` is the difference of the values at the same multiple of `w`.
  rw [smul_sub, ← map_smul, ← map_smul, e.sub_mem_ker_iff]
  exact hFG _
