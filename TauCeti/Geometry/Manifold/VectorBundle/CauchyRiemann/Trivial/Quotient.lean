/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\partial\operatorname{bar}` on functions over a quotient $`\mathbb{C} / \Lambda`

Let $`\Lambda` be a discrete subgroup of $`\mathbb{C}`, so that $`\mathbb{C} / \Lambda` is a complex
manifold whose tangent spaces are all $`\mathbb{C}`. For a function $`\sigma` on
$`\mathbb{C} / \Lambda`, $`\partial\operatorname{bar}(\sigma)` at the class of $`z` is the conjugate
Wirtinger derivative of its lift $`\sigma` composed with the quotient map
$`\mathbb{C} \to \mathbb{C} / \Lambda` at $`z`
({forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_quotientMk_apply`).
-/

public section

open scoped Manifold

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-- $`\partial\operatorname{bar}` of a function on $`\mathbb{C} / \Lambda`, at the class of
{lean}`z`, is the conjugate Wirtinger derivative of its lift to $`\mathbb{C}` at {lean}`z`. -/
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_quotientMk_apply
    (σ : ℂ ⧸ Λ → ℂ) (z v : ℂ) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ z v =
      conjWirtingerDeriv (fun w : ℂ ↦ σ w) z v := by
  have hJ : (ofComplexManifold ℂ (ℂ ⧸ Λ)) (z : ℂ ⧸ Λ) v = Complex.I * v :=
    ofComplexManifold_apply _ v
  refine ((ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction_apply σ (z : ℂ ⧸ Λ) v).trans ?_
  rw [hJ, AddSubgroup.mvfderiv_quotientMk_apply, AddSubgroup.mvfderiv_quotientMk_apply,
    conjWirtingerDeriv_apply]
  simp [Complex.real_smul]
  ring

end TauCeti
