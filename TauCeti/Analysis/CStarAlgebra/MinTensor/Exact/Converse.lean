/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Subalgebra
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Tensor
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Projection

set_option doc.verso true

/-!
# Exactness of a tensor factor and of the matrix coefficients

If $`A \otimes\min B` is exact and $`B` has a nonzero projection $`p`, then $`A` is exact
({forward}`TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_left`): $`a \mapsto a \otimes p` is an
injective star homomorphism $`A \to A \otimes\min B`
({name}`TauCeti.MinTensorProduct.tmulProjection`), along which exactness passes
({name}`TauCeti.CStarAlgebra.IsExact.of_injective`). In particular this holds for nonzero unital
$`B`, with $`p = 1`, and symmetrically for the right factor. Since
$`M_n(A) \cong M_n(\mathbb{C}) \otimes\min A`, a C⋆-algebra $`A` is exact as soon as some $`M_n(A)`
with $`n` nonempty is exact ({forward}`TauCeti.CStarAlgebra.IsExact.of_cstarMatrix`); together with
the instance {name}`TauCeti.CStarAlgebra.IsExact.cstarMatrix` this is the matrix variant
{forward}`TauCeti.CStarAlgebra.isExact_cstarMatrix_iff` of exactness.

## Main statements

* {forward}`TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_left`,
  {forward}`TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_right`: a tensor factor of an exact
  minimal tensor product is exact when the other factor has a nonzero projection;
  {forward}`TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_left_of_unital`,
  {forward}`TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_right_of_unital`: the case of a
  nonzero unital other factor.
* {forward}`TauCeti.CStarAlgebra.IsExact.of_cstarMatrix`,
  {forward}`TauCeti.CStarAlgebra.isExact_cstarMatrix_iff`: $`A` is exact iff $`M_n(A)` is exact,
  for nonempty $`n`.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra ComplexOrder

universe w

namespace TauCeti

namespace CStarAlgebra

open MinTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- *A left tensor factor of an exact C⋆-algebra is exact*, when the right factor has a nonzero
projection: {lean}`A` embeds in $`A \otimes\min B` by $`a \mapsto a \otimes p`. -/
theorem IsExact.of_minTensorProduct_left [IsExact.{w} (MinTensorProduct A B)] {p : B}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) : IsExact.{w} A :=
  .of_injective (tmulProjection hp) (tmulProjection_injective hp hp0)

/-- *A right tensor factor of an exact C⋆-algebra is exact*, when the left factor has a
nonzero projection: {lean}`B` embeds in $`A \otimes\min B` by $`b \mapsto p \otimes b`. -/
theorem IsExact.of_minTensorProduct_right [IsExact.{w} (MinTensorProduct A B)] {p : A}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) : IsExact.{w} B :=
  .of_injective (projectionTmul hp) (projectionTmul_injective hp hp0)

/-- If $`A \otimes\min B` is exact and {lean}`B` is unital and nonzero, then {lean}`A` is exact. -/
theorem IsExact.of_minTensorProduct_left_of_unital {B : Type*} [CStarAlgebra B] [Nontrivial B]
    [IsExact.{w} (MinTensorProduct A B)] : IsExact.{w} A :=
  .of_minTensorProduct_left (.one B) one_ne_zero

/-- If $`A \otimes\min B` is exact and {lean}`A` is unital and nonzero, then {lean}`B` is exact. -/
theorem IsExact.of_minTensorProduct_right_of_unital {A : Type*} [CStarAlgebra A] [Nontrivial A]
    [IsExact.{w} (MinTensorProduct A B)] : IsExact.{w} B :=
  .of_minTensorProduct_right (.one A) one_ne_zero

/-- *The matrix variant*: if $`M_n(A)` is exact for some nonempty {lean}`n`, then {lean}`A` is
exact, since $`M_n(A) \cong M_n(\mathbb{C}) \otimes\min A` and $`M_n(\mathbb{C})` is unital and
nonzero. -/
theorem IsExact.of_cstarMatrix (n : Type*) [Fintype n] [Nonempty n] [PartialOrder A]
    [StarOrderedRing A] [IsExact.{w} (CStarMatrix n n A)] : IsExact.{w} A := by
  classical
  have := IsExact.of_starAlgEquiv (cstarMatrixEquiv n A).symm
  exact .of_minTensorProduct_right_of_unital (A := CStarMatrix n n ℂ)

/-- *Exactness of matrix algebras*: for nonempty {lean}`n`, $`M_n(A)` is exact iff {lean}`A` is. -/
theorem isExact_cstarMatrix_iff (n : Type*) [Fintype n] [Nonempty n] [PartialOrder A]
    [StarOrderedRing A] : IsExact.{w} (CStarMatrix n n A) ↔ IsExact.{w} A :=
  ⟨fun _ ↦ .of_cstarMatrix n, fun _ ↦ inferInstance⟩

end CStarAlgebra

end TauCeti
