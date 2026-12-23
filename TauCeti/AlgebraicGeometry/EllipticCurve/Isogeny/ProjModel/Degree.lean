/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree and separability of the morphism of an isogeny

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic Weierstrass curves over a field $`K`, and let
$`f = \operatorname{toProjModelHom}(\varphi) : \operatorname{projModel}(W_1) \longrightarrow \operatorname{projModel}(W_2)`
be the dominant $`K`-morphism of projective models it induces. Its pullback of rational functions
$`f^* : K(E_2) \to K(E_1)` is the function-field pullback $`\varphi^* : K(W_2) \to K(W_1)` of the
isogeny, read through the identifications {name}`WeierstrassCurve.projModelFunctionFieldEquiv` of
the function fields of the projective models with those of the affine equations
({name}`TauCeti.Isogeny.projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom`). These
identifications carry the extension $`K(E_1) / f^* K(E_2)` onto the extension
$`K(W_1) / \varphi^* K(W_2)` by which Tau Ceti's isogeny theory defines the degree and separability
of $`\varphi`. So:

* the degree of $`f` as a morphism of curves, the degree $`[K(E_1) : f^* K(E_2)]` of its extension
  of function fields, is the degree of $`\varphi` ({name}`TauCeti.Isogeny.degree`);
* the extension $`K(E_1) / f^* K(E_2)` is separable exactly when $`\varphi` is separable, which by
  {name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential")}`TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero`
  means that $`\varphi` pulls the invariant differential back to a nonzero differential.

The morphism of the isogeny $`[n]`, for $`n \ne 0`, is the scheme-theoretic multiplication by $`n`
({name}`WeierstrassCurve.projModelMulBy`), which is finite and flat of rank $`n^2` at every point
({name}`WeierstrassCurve.finrank_projModelMulBy`), the degree of $`[n]`.

## Main results

* {forward}`TauCeti.Isogeny.finrank_fieldRange_functionFieldMap_toProjModelHom`: the degree of
  $`\operatorname{toProjModelHom}(\varphi)` is the degree of $`\varphi`.
* {forward}`TauCeti.Isogeny.isSeparable_fieldRange_functionFieldMap_toProjModelHom_iff`: the
  morphism $`\operatorname{toProjModelHom}(\varphi)` is separable exactly when $`\varphi` is.
* {forward}`TauCeti.Isogeny.toProjModelHom_mulByIntIsogenyOfNeZero`: the morphism of the isogeny
  $`[n]` is multiplication by $`n` on the projective model.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], II.2 and III.4.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve

universe u

-- As in `Isogeny/ProjModel.lean`, the function field of a projective model is a `K`-algebra
-- through its structure morphism, `Scheme.functionFieldBaseAlgebra`, which the curve category
-- uses.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

namespace TauCeti.Isogeny

variable {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-- The identification of $`K(E_2)` with $`K(W_2)`, carried to the images $`f^* K(E_2)` and
$`\varphi^* K(W_2)` of the two pullbacks of rational functions, for
$`f = \operatorname{toProjModelHom}(\varphi)`. -/
private noncomputable def fieldRangeEquiv (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange ≃+* φ.fieldPullback.fieldRange :=
  (φ.toProjModelHom.hom.functionFieldMap.hom.rangeRestrictFieldEquiv.symm.trans
    W₂.projModelFunctionFieldEquiv).trans φ.fieldPullback.equivFieldRange.toRingEquiv

/-- {name}`projModelFunctionFieldEquiv` carries the extension $`K(E_1) / f^* K(E_2)` onto the
extension $`K(W_1) / \varphi^* K(W_2)`, for $`f = \operatorname{toProjModelHom}(\varphi)`. -/
private theorem algebraMap_comp_fieldRangeEquiv (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (algebraMap φ.fieldPullback.fieldRange W₁.toAffine.FunctionField).comp
        (fieldRangeEquiv φ).toRingHom =
      W₁.projModelFunctionFieldEquiv.toRingHom.comp
        (algebraMap φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange
          W₁.projModel.functionField) := by
  -- both sides send `f^* z` to `φ^*` of the image of `z` in `K(W₂)`
  ext x
  simp [fieldRangeEquiv, ← projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom,
    Subfield.algebraMap_ofSubfield]

/-- *The degree of the morphism of an isogeny is the degree of the isogeny*: for the morphism
$`f = \operatorname{toProjModelHom}(\varphi)` of projective models,
$`[K(E_1) : f^* K(E_2)] = \deg \varphi`. This is the rank of $`f` at the generic point of
{lean}`projModel W₂`. -/
theorem finrank_fieldRange_functionFieldMap_toProjModelHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Module.finrank φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange
      W₁.projModel.functionField = φ.degree := by
  rw [degree_def]
  exact Algebra.finrank_eq_of_equiv_equiv _ _ (algebraMap_comp_fieldRangeEquiv φ)

/-- *The morphism of an isogeny is separable exactly when the isogeny is*: for the morphism
$`f = \operatorname{toProjModelHom}(\varphi)` of projective models, $`K(E_1) / f^* K(E_2)` is
separable exactly when $`K(W_1) / \varphi^* K(W_2)` is. By
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential")}`TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero`,
this means that {lean}`φ` pulls the invariant differential of {lean}`W₂` back to a nonzero
differential. -/
theorem isSeparable_fieldRange_functionFieldMap_toProjModelHom_iff
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Algebra.IsSeparable φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange
        W₁.projModel.functionField ↔
      Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField :=
  Algebra.IsSeparable.iff_of_equiv_equiv (fieldRangeEquiv φ) W₁.projModelFunctionFieldEquiv
    (by simpa only [RingEquiv.toRingHom_eq_coe] using algebraMap_comp_fieldRangeEquiv φ)

/-- *The morphism of the isogeny $`[n]` is multiplication by {lean}`n`* on the projective model, for
$`n \ne 0`. In particular it is finite and flat of rank $`n^2` at every point
({name}`WeierstrassCurve.finrank_projModelMulBy`). -/
@[simp]
theorem toProjModelHom_mulByIntIsogenyOfNeZero {W : WeierstrassCurve K} [W.IsElliptic] {n : ℤ}
    (hn : n ≠ 0) :
    (mulByIntIsogenyOfNeZero W.toAffine hn).toProjModelHom.hom = W.projModelMulBy n := by
  have : NeZero n := ⟨hn⟩
  have : (W.projModelMulBy n).IsOver (Spec (.of K)) :=
    ⟨by rw [over_projModel, projModelMulBy_projModelOver]⟩
  -- both are dominant `K`-morphisms of curves, with the same pullback of rational functions
  suffices h : (mulByIntIsogenyOfNeZero W.toAffine hn).toProjModelHom =
      (⟨W.projModelMulBy n⟩ : W.projModelCurve ⟶ W.projModelCurve) from congrArg (·.hom) h
  refine RegularProperCurveCat.functionFieldAlgHom_injective
    (AlgHom.ext fun z ↦ W.projModelFunctionFieldEquiv.injective ?_)
  simpa [← mulByFunctionFieldPullback_def, projModelFunctionFieldEquiv_mulByFunctionFieldPullback]
    using projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom _
      (W.projModelFunctionFieldEquiv z)

end TauCeti.Isogeny
