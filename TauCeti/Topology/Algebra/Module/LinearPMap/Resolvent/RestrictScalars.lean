/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Resolvents and restriction of scalars

A partial linear operator $`A`, a partial $`\mathbb{k}'`-linear map from $`X` to $`X` over an
algebra $`\mathbb{k}'` of a commutative ring $`\mathbb{k}` can also be read over $`\mathbb{k}`, as
$`\operatorname{restrictScalars}(\mathbb{k}, A)`. This file shows that the two resolvent notions
agree at the points of $`\mathbb{k}`: for $`mu : \mathbb{k}`,

$`mu \in \operatorname{continuousResolventSet}(\operatorname{restrictScalars}(\mathbb{k}, A)) \iff \operatorname{algebraMap}(\mathbb{k}, \mathbb{k}', mu) \in \operatorname{continuousResolventSet}(A)`,

and the resolvents themselves correspond under {name}`ContinuousLinearMap.restrictScalars`.
The actions on $`X` form a scalar tower. Only a topology on $`X` is required; neither the scalars
nor the module need norms, and addition and scalar multiplication need not be continuous.

The forward direction uses the fact that a continuous $`\mathbb{k}`-linear inverse $`R` of
$`mu \cdot I - A` is automatically $`\mathbb{k}'`-homogeneous: $`z \cdot R y` and $`R (z \cdot y)`
have the same image under $`mu \cdot I - A`, because $`A` is $`\mathbb{k}'`-linear, so they agree.

This is what lets a real-variable theorem about an operator on a complex Banach space — such as
the Laplace-transform resolvent of a C₀-semigroup, which is built over $`\mathbb{R}` — be read as a
statement about the genuinely complex resolvent set.

## Main results

* {forward}`LinearPMap.IsResolventAt.restrictScalars`: restricting scalars in an inverse of
  $`\lambda \cdot I - A`.
* {forward}`LinearPMap.map_smul_of_isResolventAt_restrictScalars`: a continuous inverse over
  $`\mathbb{k}` is $`\mathbb{k}'`-homogeneous.
* {forward}`LinearPMap.exists_isResolventAt_of_isResolventAt_restrictScalars`: it therefore comes
  from an inverse over $`\mathbb{k}'`.
* {forward}`LinearPMap.mem_continuousResolventSet_restrictScalars_iff`: the resolvent sets agree at
  the points of $`\mathbb{k}`.
* {forward}`LinearPMap.restrictScalars_resolvent`: the resolvents agree there.
-/

public section

namespace LinearPMap

variable {𝕜 𝕜' X : Type*} [CommRing 𝕜] [Ring 𝕜'] [Algebra 𝕜 𝕜'] [AddCommGroup X]
  [TopologicalSpace X] [Module 𝕜 X] [Module 𝕜' X] [IsScalarTower 𝕜 𝕜' X]
  {A : X →ₗ.[𝕜'] X} {mu : 𝕜} {R : X →L[𝕜'] X} {R₀ : X →L[𝕜] X}

/-- A continuous {lean}`𝕜`-linear inverse of $`mu \cdot I - A` respects the action of the larger
algebra {lean}`𝕜'`. No norm or topology on {lean}`𝕜'` is needed. -/
theorem map_smul_of_isResolventAt_restrictScalars
    (h : IsResolventAt (A.restrictScalars 𝕜) mu R₀) (z : 𝕜') (y : X) :
    R₀ (z • y) = z • R₀ y := by
  obtain ⟨hgraph, hleft⟩ := isResolventAt_iff_forall_mem_graph.mp h
  rw [LinearPMap.restrictScalars_graph] at hgraph hleft
  simp only [Submodule.restrictScalars_mem] at hgraph hleft
  have hz : (z • R₀ y, z • (mu • R₀ y - y)) ∈ A.graph := by
    simpa only [Prod.smul_mk] using A.graph.smul_mem z (hgraph y)
  simpa only [smul_sub, smul_comm mu z, sub_sub_cancel] using hleft _ hz

/-- An inverse of $`\operatorname{algebraMap}(\mathbb{k}, \mathbb{k}', mu) \cdot I - A` restricts to
an inverse of $`mu \cdot I - A` for the restriction of scalars. -/
theorem IsResolventAt.restrictScalars
    (h : IsResolventAt A (algebraMap 𝕜 𝕜' mu) R) :
    IsResolventAt (A.restrictScalars 𝕜) mu (R.restrictScalars 𝕜) := by
  simpa only [isResolventAt_iff_forall_mem_graph, ContinuousLinearMap.coe_restrictScalars',
    LinearPMap.restrictScalars_graph, Submodule.restrictScalars_mem, algebraMap_smul 𝕜'] using h

/-- A continuous inverse of $`mu \cdot I - A` over {lean}`𝕜` is the restriction of scalars of a
continuous inverse over {lean}`𝕜'`. -/
theorem exists_isResolventAt_of_isResolventAt_restrictScalars
    (h : IsResolventAt (A.restrictScalars 𝕜) mu R₀) :
    ∃ R : X →L[𝕜'] X, R.restrictScalars 𝕜 = R₀ ∧
      IsResolventAt A (algebraMap 𝕜 𝕜' mu) R := by
  refine ⟨{ toFun := R₀
            map_add' := R₀.map_add
            map_smul' := map_smul_of_isResolventAt_restrictScalars h
            cont := R₀.continuous }, ContinuousLinearMap.ext fun _ => rfl, ?_⟩
  simpa only [isResolventAt_iff_forall_mem_graph, LinearPMap.restrictScalars_graph,
    Submodule.restrictScalars_mem, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, algebraMap_smul 𝕜'] using h

/-- The resolvent sets of an operator and of its restriction of scalars agree at the points of the
base ring. -/
@[simp]
theorem mem_continuousResolventSet_restrictScalars_iff :
    mu ∈ (A.restrictScalars 𝕜).continuousResolventSet ↔
      algebraMap 𝕜 𝕜' mu ∈ A.continuousResolventSet := by
  rw [mem_continuousResolventSet_iff, mem_continuousResolventSet_iff]
  constructor
  · rintro ⟨R₀, hR₀⟩
    obtain ⟨R, -, hR⟩ := exists_isResolventAt_of_isResolventAt_restrictScalars hR₀
    exact ⟨R, hR⟩
  · rintro ⟨R, hR⟩
    exact ⟨R.restrictScalars 𝕜, hR.restrictScalars⟩

/-- The resolvent of the restriction of scalars is the restriction of scalars of the resolvent. -/
@[simp]
theorem restrictScalars_resolvent (h : mu ∈ (A.restrictScalars 𝕜).continuousResolventSet) :
    (A.resolvent (algebraMap 𝕜 𝕜' mu)).restrictScalars 𝕜 = (A.restrictScalars 𝕜).resolvent mu :=
  (resolvent_eq_of_isResolventAt
    (IsResolventAt.restrictScalars
      (isResolventAt_resolvent (mem_continuousResolventSet_restrictScalars_iff.mp h)))).symm

end LinearPMap
