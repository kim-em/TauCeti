/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ReducedGroupAlgebra.Powers
public import TauCeti.GroupTheory.FreeGroup.PowersPartition

set_option doc.verso true

/-!
# The trace on the reduced C⋆-algebra of a free group

A free group on a type of generators with two distinct elements is a Powers group
({name}`FreeGroup.isPowersGroup`), so Powers averaging applies to its reduced group C⋆-algebra:
every continuous tracial linear functional taking the value $`1` at the unit is the canonical trace
$`\tau(x) = \langle \delta_1, x \delta_1 \rangle`. The statement here pins the left-regular
unitaries only by their coordinate law $`(\lambda_g \xi)(h) = \xi(g^{-1} h)`, and writes the trace
as this inner product.

## Main statements

* {forward}`FreeGroup.apply_eq_inner_of_trace`: uniqueness of the trace on the reduced C⋆-algebra
  of a free group on at least two generators.

## References

* R. T. Powers, _Simplicity of the C⋆-algebra associated with the free group on two generators_,
  Duke Math. J. 42 (1975), 151–156.
* P. de la Harpe, _On simplicity of reduced C⋆-algebras of groups_, Bull. Lond. Math. Soc. 39
  (2007), 1–26, Theorem 14 and the remark on the Dixmier property.
-/

public section

open scoped lp ENNReal InnerProductSpace

namespace FreeGroup

/-- *Uniqueness of the trace on the reduced C⋆-algebra of a free group* on a type of generators with
two distinct elements, of arbitrary cardinality. Let $`\lambda_g` be the left-regular unitaries on
$`\ell^2(\operatorname{FreeGroup}(\iota))`, pinned by their coordinate law
$`(\lambda_g \xi)(h) = \xi(g^{-1} h)`. On the C⋆-algebra {lean}`TauCeti.generatedCStarAlgebra lam`
they generate, every continuous linear functional {lean}`φ` with {lean}`φ 1 = 1` and
$`\varphi(a b) = \varphi(b a)` is the canonical trace
$`x \mapsto \langle \delta_1, x \delta_1 \rangle`. -/
theorem apply_eq_inner_of_trace {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (lam : FreeGroup ι → (ℓ²(FreeGroup ι, 𝕜) →L[𝕜] ℓ²(FreeGroup ι, 𝕜)))
    (hlam : ∀ g ξ h, (lam g ξ) h = ξ (g⁻¹ * h))
    (φ : TauCeti.generatedCStarAlgebra lam →L[𝕜] 𝕜)
    (hone : φ 1 = 1) (htrace : ∀ x y, φ (x * y) = φ (y * x))
    (x : TauCeti.generatedCStarAlgebra lam) :
    φ x = ⟪lp.single 2 (1 : FreeGroup ι) (1 : 𝕜),
      (x : ℓ²(FreeGroup ι, 𝕜) →L[𝕜] ℓ²(FreeGroup ι, 𝕜))
        (lp.single 2 (1 : FreeGroup ι) (1 : 𝕜))⟫_𝕜 := by
  obtain rfl : lam = fun g ↦ (lp.leftRegular 𝕜 (FreeGroup ι) g :
      ℓ²(FreeGroup ι, 𝕜) →L[𝕜] ℓ²(FreeGroup ι, 𝕜)) := by
    funext g
    ext ξ h
    rw [hlam, lp.leftRegular_apply_apply]
  rw [(isPowersGroup a b hab).apply_eq_canonicalTrace_of_trace φ hone htrace x,
    lp.canonicalTrace_apply]

end FreeGroup
