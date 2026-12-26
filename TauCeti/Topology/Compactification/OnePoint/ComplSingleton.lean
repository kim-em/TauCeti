/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# One-point compactifications of punctured compact spaces

When $`\{x_0\}` is closed in $`K` (in particular, in any $`T_1` space), the punctured subspace
{forward_lean}`{x : K // x ≠ x₀}` embeds openly into $`K`
({forward}`TauCeti.isOpenEmbedding_complSingleton`) with complement $`\{x_0\}`
({forward}`TauCeti.notMem_range_complSingleton_iff`). When $`K` is compact Hausdorff, Mathlib's
{name}`OnePoint.equivOfIsEmbeddingOfRangeEq` identifies {forward_lean}`OnePoint {x : K // x ≠ x₀}`
homeomorphically with $`K` by sending $`\infty` to $`x_0`
({forward}`TauCeti.onePointComplSingletonHomeomorph`), including when $`K` is a singleton or $`x_0`
is isolated.
-/

public section

open Topology OnePoint

namespace TauCeti

/-- The punctured-space inclusion {lean}`{x : K // x ≠ x₀} → K` omits only {lean}`x₀`. -/
theorem notMem_range_complSingleton_iff {K : Type*} (x₀ y : K) :
    y ∉ Set.range (Subtype.val : {x : K // x ≠ x₀} → K) ↔ y = x₀ := by
  simp

/-- When $`\{x_0\}` is closed in {lean}`K` (in particular, in a $`T_1` space), the punctured-space
inclusion {lean}`{x : K // x ≠ x₀} → K` is an open embedding. -/
theorem isOpenEmbedding_complSingleton {K : Type*} [TopologicalSpace K] (x₀ : K)
    (hx₀ : IsClosed ({x₀} : Set K)) : IsOpenEmbedding (Subtype.val : {x : K // x ≠ x₀} → K) :=
  hx₀.isOpen_compl.isOpenEmbedding_subtypeVal

section Hausdorff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Every compact Hausdorff space {lean}`K` is canonically homeomorphic to the one-point extension
{lean}`OnePoint {x : K // x ≠ x₀}` of the complement of any point $`x_0 : K`, with $`\infty` sent to
{lean}`x₀` (including when {lean}`K` is a singleton or {lean}`x₀` is isolated). -/
noncomputable def onePointComplSingletonHomeomorph (x₀ : K) : OnePoint {x : K // x ≠ x₀} ≃ₜ K :=
  equivOfIsEmbeddingOfRangeEq x₀ Subtype.val Topology.IsEmbedding.subtypeVal <| by
    ext x
    simp

/-- {lean}`onePointComplSingletonHomeomorph x₀` sends a finite point {lean}`x` to {lean}`x.1`. -/
@[simp]
theorem onePointComplSingletonHomeomorph_apply_coe (x₀ : K) (x : {x : K // x ≠ x₀}) :
    onePointComplSingletonHomeomorph x₀ x = x.val := (rfl)

/-- {lean}`onePointComplSingletonHomeomorph x₀` sends $`\infty` to {lean}`x₀`. -/
@[simp]
theorem onePointComplSingletonHomeomorph_apply_infty (x₀ : K) :
    onePointComplSingletonHomeomorph x₀ ∞ = x₀ := (rfl)

/-- The inverse of {lean}`onePointComplSingletonHomeomorph x₀` sends {lean}`x₀` to $`\infty`. -/
@[simp]
theorem onePointComplSingletonHomeomorph_symm_apply_self (x₀ : K) :
    (onePointComplSingletonHomeomorph x₀).symm x₀ = ∞ := by
  rw [Homeomorph.symm_apply_eq]
  rfl

/-- Away from {lean}`x₀`, the inverse of {lean}`onePointComplSingletonHomeomorph x₀` embeds
{lean}`x` into {lean}`OnePoint {x : K // x ≠ x₀}`. -/
theorem onePointComplSingletonHomeomorph_symm_apply_of_ne {x₀ x : K} (hx : x ≠ x₀) :
    (onePointComplSingletonHomeomorph x₀).symm x = (⟨x, hx⟩ : {x : K // x ≠ x₀}) := by
  rw [Homeomorph.symm_apply_eq]
  rfl

/-- On a punctured point {lean}`x : {x : K // x ≠ x₀}`,
{lean}`(onePointComplSingletonHomeomorph x₀).symm x.1` recovers {lean}`x`. -/
@[simp]
theorem onePointComplSingletonHomeomorph_symm_apply_coe (x₀ : K) (x : {x : K // x ≠ x₀}) :
    (onePointComplSingletonHomeomorph x₀).symm x.val = x :=
  onePointComplSingletonHomeomorph_symm_apply_of_ne x.property

end Hausdorff

end TauCeti
