/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
public import TauCeti.RingTheory.Idempotents.Lifting.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting degree-zero idempotents from cyclotomic quotients

Let $`k` be an Artinian commutative coefficient ring, for example a field, and suppose the
degree-zero part $`R(\nu)_0` of the fixed-content quiver Hecke algebra is integral over $`k`, as it
is for homogeneous parameters. Then every idempotent of degree zero of a fixed-content cyclotomic
quotient $`R^{\Lambda}(\nu)` is the image of an idempotent of degree zero of $`R(\nu)`. The
analogous statement for the cyclotomic quotient $`R^{\Lambda}_n` of the quiver Hecke algebra $`R_n`
on $`n` strands is
{name (scope := "TauCeti.RepresentationTheory.KLR.Cyclotomic.IdempotentLift")}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_isIdempotentElem_mem_gradedPiece_zero_mkAlgHom_eq`.

The quotient map $`R(\nu) \to R^{\Lambda}(\nu)` maps the degree-$`d` piece onto the degree-$`d`
piece ({name}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentGradedPiece_eq_map`), for all
parameters. For homogeneous parameters the degree-zero piece $`R(\nu)_0` is a finite $`k`-module
({name (scope := "TauCeti.RepresentationTheory.KLR.Content.GradedFinite")}`TauCeti.KLR.QuiverHeckeAlgebra.instFiniteContentGradedPiece`).
Whenever $`R(\nu)_0` is integral over $`k`, idempotents lift along the surjection
$`R(\nu)_0 \to R^{\Lambda}(\nu)_0` ({name}`SetLike.GradeZero.exists_isIdempotentElem_map_eq`). This
needs no condition on the kernel of the degree-zero restriction, the intersection of the full
cyclotomic ideal with $`R(\nu)_0`.

Over a field, the graded indecomposable projective $`R^{\Lambda}(\nu)`-modules are the shifts of the
$`R^{\Lambda}(\nu)e` for primitive idempotents $`e` of $`R^{\Lambda}(\nu)_0`. If $`e'` is an
idempotent of $`R(\nu)_0` lifting $`e`, then $`R^{\Lambda}(\nu)e` is the base change of the
projective $`R(\nu)e'`. This is the reason extension of scalars is surjective on the split
Grothendieck groups of finitely generated graded projective modules.

## Main results

* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq)}`exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq`:
  degree-zero idempotents of $`R^{\Lambda}(\nu)` lift to degree-zero idempotents of $`R(\nu)`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the surjectivity of
  $`K_0(R(\nu)) \to K_0(R^{\Lambda}(\nu))`.
* {name}`IsIntegral.exists_isIdempotentElem_mem_adjoin_map_eq` for the integral lifting argument.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

variable [IsArtinianRing k]

/-- *Degree-zero idempotents lift from fixed-content cyclotomic quotients.* If the degree-zero part
of $`R(\nu)` is integral over an Artinian commutative ring, for example for homogeneous parameters,
every idempotent of degree zero of $`R^{\Lambda}(\nu)` is the image of an idempotent of degree zero
of $`R(\nu)`. -/
theorem exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq
    (ν : I →₀ ℕ)
    [Algebra.IsIntegral k (QuiverHeckeAlgebra.contentGradedPiece P (n := n) ν 0)]
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner}
    (hx : x ∈ contentGradedPiece P Λ ν 0) (hxe : IsIdempotentElem x) :
    ∃ a ∈ QuiverHeckeAlgebra.contentGradedPiece P ν 0, IsIdempotentElem a ∧
      contentMkAlgHom ν a = x := by
  rw [contentGradedPiece_eq_map] at hx
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hx
  exact SetLike.GradeZero.exists_isIdempotentElem_map_eq _ (contentMkAlgHom ν) hb hxe

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
