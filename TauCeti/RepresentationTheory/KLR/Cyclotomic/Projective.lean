/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.DegreeZero
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Induction
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.IdempotentLift
public import TauCeti.RepresentationTheory.KLR.GradedFinite
import scripts.DocRoles

set_option doc.verso true

/-!
# Graded indecomposable projectives of cyclotomic quiver Hecke algebras

Over a field and for homogeneous parameters, $`R^{\Lambda}_n` is a finite-dimensional graded
algebra, and every finite graded indecomposable projective $`R^{\Lambda}_n`-module is a shift of
$`R^{\Lambda}_n e` for a primitive idempotent $`e` of its degree-zero part
({name}`TauCeti.exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective`).
Lifting $`e` to $`R_n`
({name (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_isIdempotentElem_mem_gradedPiece_zero_mkAlgHom_eq)}`exists_isIdempotentElem_mem_gradedPiece_zero_mkAlgHom_eq`)
shows that these projectives are the $`R^{\Lambda}_n \bar{e}` for the images {forward_lean}`ē` of
degree-zero idempotents of $`R_n`, and so their classes span
$`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}_n)`.

Graded extension of scalars $`P \mapsto R^{\Lambda}_n \otimes_{R_n} P` along the quotient map
({name}`GradedAlgHom.gradedFiniteProjectiveModulesK0Extend`) sends $`[R_n e]` to
$`[R^{\Lambda}_n \bar{e}]`, since $`R^{\Lambda}_n \otimes_{R_n} R_n e \cong R^{\Lambda}_n \bar{e}`,
so the spanning statement makes it surjective
({forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.mkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective)}`mkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective`).
This concerns the total strand algebra for finite colour types. Fixed-content surjectivity
$`K_0(R(\nu)) \to K_0(R^{\Lambda}(\nu))`, also for finite colour types, is proved in
{module -checked}`TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Projective`. For an arbitrary
colour type,
{name (scope := "TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict")}`TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra`
is by definition such a quotient for the data restricted to the finite support of $`\nu`, so that
theorem applies to it.

## Main results

* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.isExhaustiveGradedIndecomposableProjectiveFamily_mkAlgHom)}`isExhaustiveGradedIndecomposableProjectiveFamily_mkAlgHom`:
  the $`R^{\Lambda}_n \bar{e}` exhaust the finite graded indecomposable projective
  $`R^{\Lambda}_n`-modules up to shift.
* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.span_range_laurentK0_gradedIdempotentProjective_mkAlgHom)}`span_range_laurentK0_gradedIdempotentProjective_mkAlgHom`:
  their classes span $`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}_n)` over
  $`\mathbb{Z}[q,q^{-1}]`.
* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.mkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective)}`mkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective`:
  every class of $`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}_n)` comes from $`R_n` by
  extension of scalars.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. *190* (2012), §6, for the graded
  indecomposable projectives of cyclotomic quiver Hecke algebras.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u v

variable {I : Type u} {k : Type v} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ} [Fact P.IsHomogeneous]

/-- *The graded indecomposable projectives of $`R^{\Lambda}_n` come from $`R_n`.* Over a field and
for homogeneous parameters, every finite graded indecomposable projective $`R^{\Lambda}_n`-module is
an internal shift of $`R^{\Lambda}_n e` for the image $`e` of an idempotent of degree zero of
$`R_n`. -/
theorem isExhaustiveGradedIndecomposableProjectiveFamily_mkAlgHom :
    IsExhaustiveGradedIndecomposableProjectiveFamily
      (fun a : {a : QuiverHeckeAlgebra P n //
          a ∈ QuiverHeckeAlgebra.gradedPiece P n 0 ∧ IsIdempotentElem a} =>
        gradedIdempotentProjective (a.property.2.map (mkAlgHom (Λ := Λ)))
          (mkAlgHom_mem_gradedPiece a.property.1)) :=
  isExhaustiveGradedIndecomposableProjectiveFamily_gradedIdempotentProjective_map mkAlgHom
    (fun _ hb => mkAlgHom_mem_gradedPiece hb)
    fun _ hx hxe => exists_isIdempotentElem_mem_gradedPiece_zero_mkAlgHom_eq hx hxe

/-- *The classes $`[R^{\Lambda}_n \bar{e}]` span
$`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}_n)`* over $`\mathbb{Z}[q,q^{-1}]`, for
{forward_lean}`ē` running over the images of the idempotents of degree zero of $`R_n`, over a field
and for homogeneous parameters. -/
theorem span_range_laurentK0_gradedIdempotentProjective_mkAlgHom :
    Submodule.span (LaurentPolynomial ℤ) (Set.range fun a : {a : QuiverHeckeAlgebra P n //
        a ∈ QuiverHeckeAlgebra.gradedPiece P n 0 ∧ IsIdempotentElem a} =>
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure (gradedPiece P n Λ))
        (gradedIdempotentProjective (a.property.2.map (mkAlgHom (Λ := Λ)))
          (mkAlgHom_mem_gradedPiece a.property.1))) = ⊤ :=
  span_range_laurentK0_projective_of_eq_top _
    isExhaustiveGradedIndecomposableProjectiveFamily_mkAlgHom

/-- *Every graded projective class of $`R^{\Lambda}_n` comes from $`R_n`.* Over a field and for
homogeneous parameters, graded extension of scalars
$`K_0^{\mathrm{gr}}(\operatorname{proj} R_n) \to K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}_n)`,
$`[P] \mapsto [R^{\Lambda}_n \otimes_{R_n} P]`, is surjective: its image contains the classes
$`[R^{\Lambda}_n \bar{e}]`, which span. -/
theorem mkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective :
    Function.Surjective
      (mkGradedAlgHom (P := P) (n := n) (Λ := Λ)).gradedFiniteProjectiveModulesK0Extend := by
  apply GradedAlgHom.gradedFiniteProjectiveModulesK0Extend_surjective_of_span
  simpa only [mkGradedAlgHom_apply] using
    (span_range_laurentK0_gradedIdempotentProjective_mkAlgHom (P := P) (Λ := Λ) (n := n))

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
