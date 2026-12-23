/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Normed.Module.ContinuousInverse
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.GeneralizedInverse
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Operators with a generalized inverse

A generalized inverse of a continuous linear map $`T` from $`E` to $`F` over $`\Bbbk` is a
continuous linear map $`S` from $`F` to $`E` over $`\Bbbk` with $`T \circ S \circ T = T`
({name}`ContinuousLinearMap.HasGeneralizedInverse`). This file shows that Fredholm operators and
operators of finite rank have one.

## Main results

* {forward}`ContinuousLinearMap.FredholmPackage.hasGeneralizedInverse`,
  {forward}`ContinuousLinearMap.IsFredholm.hasGeneralizedInverse`: a Fredholm operator between
  topological vector spaces over a complete nontrivially normed field has a generalized inverse, the
  quasi-inverse {name}`ContinuousLinearMap.FredholmPackage.quasiInverse` of a Fredholm package
  ({name}`ContinuousLinearMap.FredholmPackage.comp_quasiInverse_comp`).
* {forward}`ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_codomain`: over any
  complete nontrivially normed field, a continuous linear map into a finite-dimensional Hausdorff
  topological vector space has a generalized inverse. Neither $`\mathbb{R}` or $`\mathbb{C}` nor
  local convexity is needed here.

Operators of finite rank, in particular those out of a finite-dimensional space, are covered over
$`\mathbb{R}` or $`\mathbb{C}` by
{name}`ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_range` in
{module}`TauCeti.Analysis.Normed.Module.ContinuousInverse`, which this file imports publicly.

## References

* T. Diez and G. Rudolph, _Normal form of equivariant maps in infinite dimensions_, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2: Definition 2.9 and the remark after it for
  Fredholm operators, Lemma 2.2 (the case $`P = \{0\}`) for operators of finite rank.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

section Fredholm

namespace FredholmPackage

variable {T : E →L[𝕜] F}

/-- An operator with a Fredholm package has a generalized inverse, the quasi-inverse of the
package. -/
theorem hasGeneralizedInverse (pkg : FredholmPackage T) : T.HasGeneralizedInverse :=
  ⟨pkg.quasiInverse, pkg.comp_quasiInverse_comp⟩

end FredholmPackage

/-- A Fredholm operator between topological vector spaces over a complete nontrivially normed
field has a generalized inverse. -/
theorem IsFredholm.hasGeneralizedInverse [CompleteSpace 𝕜] [IsTopologicalAddGroup E]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.HasGeneralizedInverse :=
  let ⟨pkg⟩ := hT.nonempty_fredholmPackage
  pkg.hasGeneralizedInverse

end Fredholm

/-- Over a complete nontrivially normed field, a continuous linear map from a topological vector
space into a finite-dimensional Hausdorff topological vector space has a generalized inverse. -/
theorem hasGeneralizedInverse_of_finiteDimensional_codomain [CompleteSpace 𝕜]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [T2Space F] [FiniteDimensional 𝕜 F] (T : E →L[𝕜] F) : T.HasGeneralizedInverse := by
  -- An algebraic pseudo-inverse is continuous, since its domain `F` is finite-dimensional.
  obtain ⟨S, hS⟩ := (T : E →ₗ[𝕜] F).exists_comp_comp_eq_self
  refine ⟨LinearMap.toContinuousLinearMap S, ext fun x ↦ ?_⟩
  simpa using LinearMap.congr_fun hS x

end ContinuousLinearMap
