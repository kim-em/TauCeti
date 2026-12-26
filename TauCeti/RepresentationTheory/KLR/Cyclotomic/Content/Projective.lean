/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.DegreeZero
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Induction
public import TauCeti.RepresentationTheory.KLR.Content.GradedFinite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.IdempotentLift
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Graded indecomposable projectives of fixed-content cyclotomic quotients

Over a field and for homogeneous parameters, every finite graded indecomposable projective module
over a fixed-content cyclotomic quotient $`R^{\Lambda}(\nu)` is an internal shift of
$`R^{\Lambda}(\nu)\bar{e}` for the image {forward_lean}`ē` of a degree-zero idempotent of $`R(\nu)`,
and the classes of these projectives span $`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}(\nu))`
over $`\mathbb{Z}[q,q^{-1}]`. The finite-dimensional input is
{name}`TauCeti.exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective`, and
the lifting input is
{name (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq)}`exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq`.

Extension of scalars along
{name (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentMkGradedAlgHom)}`contentMkGradedAlgHom`
sends $`[R(\nu)e]` to $`[R^{\Lambda}(\nu)\bar{e}]`, so these spanning classes are in its image and
the induced map on projective $`K_0` is surjective. For arbitrary colour types, apply this result to
the parameters and weight restricted to the finite support of $`\nu`, as in the file on content
cyclotomic quiver Hecke algebras.

## Main results

* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.isExhaustiveGradedIndecomposableProjectiveFamily_contentMkGradedAlgHom)}`isExhaustiveGradedIndecomposableProjectiveFamily_contentMkGradedAlgHom`:
  every finite graded indecomposable projective $`R^{\Lambda}(\nu)`-module is a shift of
  $`R^{\Lambda}(\nu)\bar{e}` for the image {forward_lean}`ē` of a degree-zero idempotent of
  $`R(\nu)`.
* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.span_range_laurentK0_gradedIdempotentProjective_contentMkGradedAlgHom)}`span_range_laurentK0_gradedIdempotentProjective_contentMkGradedAlgHom`:
  the classes of these $`R^{\Lambda}(\nu)\bar{e}` span
  $`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}(\nu))` over $`\mathbb{Z}[q,q^{-1}]`.
* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentMkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective)}`contentMkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective`:
  extension of scalars is surjective on fixed-content projective $`K_0` for finite colour types.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. *190* (2012), §6, for the graded
  indecomposable projectives of cyclotomic quiver Hecke algebras.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

universe u v

variable {I : Type u} {k : Type v} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ} [Fact P.IsHomogeneous]

/-- *The graded indecomposable projectives of $`R^{\Lambda}(\nu)` come from $`R(\nu)`.* Over a field
and for homogeneous parameters, every finite graded indecomposable projective
$`R^{\Lambda}(\nu)`-module is an internal shift of $`R^{\Lambda}(\nu)e` for the image {name}`e` of
an idempotent of degree zero of $`R(\nu)`. -/
theorem isExhaustiveGradedIndecomposableProjectiveFamily_contentMkGradedAlgHom (ν : I →₀ ℕ) :
    IsExhaustiveGradedIndecomposableProjectiveFamily
      (fun a : {a : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner //
          a ∈ QuiverHeckeAlgebra.contentGradedPiece P ν 0 ∧ IsIdempotentElem a} =>
        gradedIdempotentProjective (a.property.2.map (contentMkGradedAlgHom P Λ ν))
          ((contentMkGradedAlgHom P Λ ν).map_mem a.property.1)) :=
  isExhaustiveGradedIndecomposableProjectiveFamily_gradedIdempotentProjective_map
    (contentMkGradedAlgHom P Λ ν) (fun _ hb => (contentMkGradedAlgHom P Λ ν).map_mem hb)
    fun _ hx hxe => by
      simpa only [contentMkGradedAlgHom_apply, SetLike.mem_coe] using
        exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq ν hx hxe

/-- *The classes $`[R^{\Lambda}(\nu)\bar{e}]` span
$`K_0^{\mathrm{gr}}(\operatorname{proj} R^{\Lambda}(\nu))`* over $`\mathbb{Z}[q,q^{-1}]`, for
{forward_lean}`ē` running over the images of the idempotents of degree zero of $`R(\nu)`, over a
field and for homogeneous parameters. -/
theorem span_range_laurentK0_gradedIdempotentProjective_contentMkGradedAlgHom (ν : I →₀ ℕ) :
    Submodule.span (LaurentPolynomial ℤ) (Set.range fun a :
        {a : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner //
          a ∈ QuiverHeckeAlgebra.contentGradedPiece P ν 0 ∧ IsIdempotentElem a} =>
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure
          (contentGradedPiece P Λ (n := n) ν))
        (gradedIdempotentProjective (a.property.2.map (contentMkGradedAlgHom P Λ ν))
          ((contentMkGradedAlgHom P Λ ν).map_mem a.property.1))) = ⊤ :=
  span_range_laurentK0_projective_of_eq_top _
    (isExhaustiveGradedIndecomposableProjectiveFamily_contentMkGradedAlgHom ν)

/-- *Every graded projective class of $`R^{\Lambda}(\nu)` comes from $`R(\nu)`.* Over a field and
for homogeneous parameters, graded extension of scalars along the fixed-content quotient map is
surjective on projective $`K_0`: its image contains the spanning classes
$`[R^{\Lambda}(\nu)\bar{e}]`. -/
theorem contentMkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective (ν : I →₀ ℕ) :
    Function.Surjective
      (contentMkGradedAlgHom P Λ (n := n) ν).gradedFiniteProjectiveModulesK0Extend :=
  (contentMkGradedAlgHom P Λ ν).gradedFiniteProjectiveModulesK0Extend_surjective_of_span
    (span_range_laurentK0_gradedIdempotentProjective_contentMkGradedAlgHom ν)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
