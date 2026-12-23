/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DirectSum
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Projections and inclusions of orthogonal direct sums of Hermitian bundles

Let $`E_1`, $`E_2` be smooth complex vector bundles with Hermitian metrics over a manifold $`M`
modelled on $`\mathbb{R}^n`, and {forward_lean}`TauCeti.HermitianSum ℂ E₁ E₂` their direct sum with
the orthogonal sum of the metrics. Its smooth sections are by definition those of
$`E_1 \times^b E_2`, and its projections and inclusions of sections
({name}`TauCeti.HermitianSum.fstLinearMap` and its analogues) are those of the product. This file
records the consequences for pseudodifferential operators: the projections and inclusions have order
$`0` ({forward}`TauCeti.HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators`
and its analogues), and at every nonzero covector their principal symbols are the projections and
inclusions of the fibres, read through the identifications {name}`TauCeti.HermitianSum.toProd` at
$`x` of the fibres with products
({forward}`TauCeti.HermitianSum.sectionClassicalPrincipalSymbol_fstLinearMap` and its analogues).

These are the statements used for the folded operators of elliptic complexes, which act between
such orthogonal sums of the bundles of even and of odd degree.

## Main results

* {forward}`TauCeti.HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  {forward}`TauCeti.HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  {forward}`TauCeti.HermitianSum.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  {forward}`TauCeti.HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators`: the
  projections and inclusions have order $`0`.
* {forward}`TauCeti.HermitianSum.sectionClassicalPrincipalSymbol_fstLinearMap`,
  {forward}`TauCeti.HermitianSum.sectionClassicalPrincipalSymbol_sndLinearMap`,
  {forward}`TauCeti.HermitianSum.sectionClassicalPrincipalSymbol_inlLinearMap`,
  {forward}`TauCeti.HermitianSum.sectionClassicalPrincipalSymbol_inrLinearMap`: their principal
  symbols.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

namespace HermitianSum

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁]
  [VectorBundle ℂ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]

/-! ### Order $`0` -/

-- The projections and inclusions of `HermitianSum ℂ E₁ E₂` are by definition those of `E₁ ×ᵇ E₂`
-- (`ContMDiffSection.fstLinearMap` and its analogues), so the product lemmas apply after unfolding
-- `HermitianSum ℂ E₁ E₂`.

/-- The projection $`\Gamma(E_1 \oplus E_2) \to \Gamma(E_1)` has order $`0`. -/
theorem fstLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    fstLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  TauCeti.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators

/-- The projection $`\Gamma(E_1 \oplus E_2) \to \Gamma(E_2)` has order $`0`. -/
theorem sndLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    sndLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  TauCeti.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators

/-- The inclusion $`\Gamma(E_1) \to \Gamma(E_1 \oplus E_2)` has order $`0`. -/
theorem inlLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    inlLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  TauCeti.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators

/-- The inclusion $`\Gamma(E_2) \to \Gamma(E_1 \oplus E_2)` has order $`0`. -/
theorem inrLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    inrLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  TauCeti.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators

/-! ### Principal symbols -/

variable [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] {x : M}
  {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}

-- The projections and inclusions of `HermitianSum ℂ E₁ E₂` are by definition those of `E₁ ×ᵇ E₂`,
-- and `HermitianSum.toProd x` is by definition `LinearEquiv.refl`, so the symbols are those of the
-- product projections and inclusions (`TauCeti.sectionClassicalPrincipalSymbol_fstLinearMap` and
-- its analogues) up to unfolding.

/-- The projection $`\Gamma(E_1 \oplus E_2) \to \Gamma(E_1)` has principal symbol of order $`0` the
projection $`(v_1, v_2) \mapsto v_1` of the fibres at every nonzero covector $`\xi \in T^*_x M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_fstLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (fstLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) x ξ =
      LinearMap.fst ℂ (E₁ x) (E₂ x) ∘ₗ (toProd x).toLinearMap :=
  TauCeti.sectionClassicalPrincipalSymbol_fstLinearMap hξ

/-- The projection $`\Gamma(E_1 \oplus E_2) \to \Gamma(E_2)` has principal symbol of order $`0` the
projection $`(v_1, v_2) \mapsto v_2` of the fibres at every nonzero covector $`\xi \in T^*_x M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_sndLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (sndLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) x ξ =
      LinearMap.snd ℂ (E₁ x) (E₂ x) ∘ₗ (toProd x).toLinearMap :=
  TauCeti.sectionClassicalPrincipalSymbol_sndLinearMap hξ

/-- The inclusion $`\Gamma(E_1) \to \Gamma(E_1 \oplus E_2)` has principal symbol of order $`0` the
inclusion $`v_1 \mapsto (v_1, 0)` of the fibres at every nonzero covector $`\xi \in T^*_x M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_inlLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (inlLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) x ξ =
      (toProd x).symm.toLinearMap ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x) :=
  TauCeti.sectionClassicalPrincipalSymbol_inlLinearMap hξ

/-- The inclusion $`\Gamma(E_2) \to \Gamma(E_1 \oplus E_2)` has principal symbol of order $`0` the
inclusion $`v_2 \mapsto (0, v_2)` of the fibres at every nonzero covector $`\xi \in T^*_x M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_inrLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (inrLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞) x ξ =
      (toProd x).symm.toLinearMap ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x) :=
  TauCeti.sectionClassicalPrincipalSymbol_inrLinearMap hξ

end HermitianSum

end TauCeti
