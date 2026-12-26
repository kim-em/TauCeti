/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.RepresentationTheory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric operators from unitary representations

Let $`\sigma` be a representation of a group $`G` on an inner product space over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, and suppose $`\sigma` is unitary: every $`\sigma g`
preserves the inner product. Then the adjoint of $`\sigma g` is $`\sigma g^{-1}`, so a group-algebra
element $`a`, a finitely supported combination of group elements, acts by the symmetric operator
$`\sigma(a) = \sum_g a(g) \sigma(g)` whenever its coefficients satisfy
$`a(g^{-1}) = \operatorname{conj}(a(g))` for every $`g`. If $`a` is moreover idempotent,
$`\sigma(a)` is a symmetric projection, which by
{name}`LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range` is the orthogonal projection
onto its range.

This is how group-algebra idempotents become orthogonal projectors: it applies to the primitive
central idempotents of a complex group algebra, whose coefficients have this symmetry because
inversion conjugates character values, and verbatim over $`\mathbb{R}` to real idempotents such as
those of real-valued linear characters.

## Main statements

* {forward}`Representation.adjoint_eq_inv`: on a finite-dimensional space, the adjoint of
  $`\sigma g` is $`\sigma g^{-1}` when $`\sigma g` preserves norms.
* {forward}`Representation.isSymmetric_asAlgebraHom`: a conjugate-symmetric group-algebra element
  acts by a symmetric operator in a unitary representation.
* {forward}`Representation.isSymmetricProjection_asAlgebraHom`: a conjugate-symmetric idempotent
  acts by a symmetric projection.
-/

public section

open scoped InnerProductSpace MonoidAlgebra

namespace Representation

/-! ### Symmetric operators from a unitary representation -/

section Unitary

variable {𝕜 G W : Type*} [RCLike 𝕜] [Group G]
  [SeminormedAddCommGroup W] [InnerProductSpace 𝕜 W] (σ : Representation 𝕜 G W)

/-- *A conjugate-symmetric group-algebra element acts by a symmetric operator in a unitary
representation.* If every $`\sigma g` preserves the inner product, the adjoint of $`\sigma g` is
$`\sigma g^{-1}`, so $`\sum_g a(g) \sigma(g)` is symmetric as soon as
$`a(g^{-1}) = \operatorname{conj}(a(g))` for every $`g`. -/
theorem isSymmetric_asAlgebraHom (hσ : ∀ g v w, ⟪σ g v, σ g w⟫_𝕜 = ⟪v, w⟫_𝕜) {a : 𝕜[G]}
    (ha : ∀ g, a.coeff g⁻¹ = star (a.coeff g)) : (σ.asAlgebraHom a).IsSymmetric := by
  intro v w
  -- The support of `a` is closed under inversion, so inversion reindexes the two sums.
  have hsupp : ∀ g ∈ a.coeff.support, g⁻¹ ∈ a.coeff.support := fun g hg => by
    rw [Finsupp.mem_support_iff, ha, star_ne_zero]
    exact Finsupp.mem_support_iff.mp hg
  simp only [asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_nbij' (·⁻¹) (·⁻¹) hsupp hsupp (by simp) (by simp) fun g _ => ?_
  have hinv : ⟪v, σ g⁻¹ w⟫_𝕜 = ⟪σ g v, w⟫_𝕜 := by
    rw [← hσ g, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  simp [ha, hinv]

/-- *A conjugate-symmetric idempotent of the group algebra acts by a symmetric projection* in a
unitary representation, that is, by an orthogonal projection
({name}`LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range`). -/
theorem isSymmetricProjection_asAlgebraHom (hσ : ∀ g v w, ⟪σ g v, σ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {a : 𝕜[G]} (ha : ∀ g, a.coeff g⁻¹ = star (a.coeff g)) (he : IsIdempotentElem a) :
    (σ.asAlgebraHom a).IsSymmetricProjection :=
  ⟨he.map σ.asAlgebraHom, σ.isSymmetric_asAlgebraHom hσ ha⟩

end Unitary

/-! ### Adjoints in a norm-preserving representation -/

section Adjoint

variable {𝕜 G W : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  (σ : Representation 𝕜 G W)

/-- *The adjoint of {lean}`σ g` is {lean}`σ g⁻¹`* if {lean}`σ g` preserves norms on a
finite-dimensional inner product space. -/
theorem adjoint_eq_inv {g : G} (hσ : ∀ v, ‖σ g v‖ = ‖v‖) : (σ g).adjoint = σ g⁻¹ := by
  let U : W ≃ₗᵢ[𝕜] W := LinearIsometryEquiv.ofLinearIsometry ⟨σ g, hσ⟩ (σ g⁻¹)
    (by simp [← Module.End.mul_eq_comp, ← map_mul, Module.End.one_eq_id])
    (by simp [← Module.End.mul_eq_comp, ← map_mul, Module.End.one_eq_id])
  exact U.adjoint_toLinearMap_eq_symm

end Adjoint

end Representation

