/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cokernels of inclusions of subobjects

For subobjects $`A \le B` of an object $`X`, the cokernel of the inclusion
{name (full := CategoryTheory.Subobject.ofLE)}`Subobject.ofLE` $`A \to B` is
the quotient $`B / A`. This file records that this quotient only depends on $`A` and $`B` up to
equality ({forward}`CategoryTheory.Subobject.cokernelOfLEIsoOfEq`), which is used to rewrite the
indices of the graded pieces of a filtration.

## Main definitions

* {forward}`CategoryTheory.Subobject.cokernelOfLEIsoOfEq`: the canonical isomorphism between the
  cokernels of the inclusions of equal pairs of subobjects. It is induced by the inclusion
  $`B \le B'` ({forward}`CategoryTheory.Subobject.π_cokernelOfLEIsoOfEq_hom`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {X : C}

/-- The cokernel of an inclusion $`A \le B` of subobjects is unchanged, up to the canonical
isomorphism, when {lean}`A` and {lean}`B` are replaced by equal subobjects. -/
noncomputable def cokernelOfLEIsoOfEq {A B A' B' : Subobject X} (hA : A = A') (hB : B = B')
    (h : A ≤ B) (h' : A' ≤ B') [HasCokernel (ofLE A B h)] [HasCokernel (ofLE A' B' h')] :
    cokernel (ofLE A B h) ≅ cokernel (ofLE A' B' h') :=
  eqToIso (by subst hA hB; rfl)

/-- The isomorphism {name}`CategoryTheory.Subobject.cokernelOfLEIsoOfEq` is induced by the inclusion
of {lean}`B` into the equal subobject {lean}`B'`. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLEIsoOfEq_hom {A B A' B' : Subobject X} (hA : A = A') (hB : B = B')
    (h : A ≤ B) (h' : A' ≤ B') [HasCokernel (ofLE A B h)] [HasCokernel (ofLE A' B' h')] :
    cokernel.π (ofLE A B h) ≫ (cokernelOfLEIsoOfEq hA hB h h').hom =
      ofLE B B' hB.le ≫ cokernel.π (ofLE A' B' h') := by
  subst hA hB
  simp [cokernelOfLEIsoOfEq, ofLE_refl]

end CategoryTheory.Subobject
